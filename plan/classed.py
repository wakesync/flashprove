# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof for all models of a class (spec/HIDING.md, section 6). It also shows that the words have their form."""

from collections import defaultdict
from functools import cache, partial, reduce
from types import MappingProxyType, SimpleNamespace

from plan import once
from plan.program import Array, ceil_div, log2
from plan.rationals import PRIME
from plan.rooms import Mask, alive, masks_of
from plan.tensors import Axis, Told, Virtual, Weight, sizes
from plan.tiles import Shape, cut_short, lay

LOW = range(-128 * 257, 127 * 257 + 1)  # what two digits can hold
JOINS = 0.75  # of the coins that a round's work pays for


class Flat(SimpleNamespace):
    __hash__, __eq__ = object.__hash__, object.__eq__


class Chunk(once.Tree):
    """Some rows of a region, with a row of the array for each tile. A tile's points are those of its tensor's set.
    Where it has none, all nodes are 0, and 1 stands for their product."""

    summand = None

    def __init__(self, commitment, number, first, rows, sets):
        self.commitment, self.number, self.first, self.sets, self.depth = commitment, number, first, sets, 0
        region = self.region
        self.rows = cut_short(rows, min(max(alive(region.rows) - first, 0), rows))
        self.bits, self.along = region.bits or 0, region.places >> (region.bits or 0)
        self.array = Array(
            None,
            {
                "row": cut_short(rows * self.along, self.rows.live * self.along),
                "col": region.shapes[0].width << self.bits,
            },
        )

    @property
    def region(self):
        return self.commitment.handle.long_rows.regions[self.number]

    def members(self):
        return [s for s in self.region.shapes if s.name in self.sets]

    def held(self, p):
        return lay(p, self.members(), self.first * self.region.places, self.array.axes)

    def start(self, points, on_tiles):
        self.points, self.points_of, tiles = next(iter(points.values())), points, self.array.axes["row"]
        self.x, self.used = (a.slice("tile", self.first * self.along, tiles).rename(tile="row") for a in on_tiles)
        return self

    def apart(self):
        return [self]

    def nodes(self, p, out=None):
        axes = self.axes() | (
            {} if self.summand else {"row": int(self.array.axes["row"])}
        )  # The first weights aren't 0 on blank rows.
        out = out or p.zero(p.field("products", True, **self.points.axes, **axes))
        tiles, (_, length), (_, n) = self.array.axes["row"].live, self.array.axes.values(), self.axes().values()
        for s in self.members():
            start = (s.first >> self.bits) - self.first * self.along
            start, end = max(start, 0), min(start + (s.count >> self.bits), tiles)
            for i in range(2 * (start < end)):
                to = Array(
                    out.buffer,
                    {"i": (end - start) * n},
                    offset=alive(out.offset) + i * alive(out.strides["point"]) + start * n,
                )
                x = self.points_of[self.sets[s.name]].at(point=i)
                p.emit(
                    "products",
                    {
                        "out": to.spot(),
                        "in": self.array.but(offset=start * length).start(),
                        "n": to.size,
                        "run": 2**self.depth,
                        "x": x.spot(),
                    },
                    [self.array, x],
                    [to],
                    can="p",
                )
        return out

    def whole(self, a):
        return a.but(axes={axis: int(n) for axis, n in a.axes.items()})

    def top(self, p, out):
        self.unused = p.sum(p.sum("row", self.whole(self.used), scale=-1), add=True)
        p.sum(self.whole(self.nodes(p, out)), self.unused, add=True)

    def take(self, e, weights):
        self.weights = [weights[0], *map(self.whole, (weights[1], self.used))]
        e.constant(weights[0], e.p.sum("", e.p.sum("row", self.weights[1]), self.unused))

    def on_rows(self, p, s):
        self.summand = s
        return p.sum("row", s.eq("row").but(axes=self.used.axes), self.used)

    def claim(self, p, e):
        (on_point, on_row, on_col), s, half = self.weights, self.summand, self.region.shapes[0].width // 2
        e.constant(on_point, self.x, on_row, p.sum("", on_col))
        on_word = p.sum(
            "i half", s.point.eq(s.at["col"], i=half), s.coefs[0].but(axes={"half": 2}, strides={"half": 1})
        )
        on_tile, on_low = p.sum("row", p.sum("", on_point), on_row, scale=-1), s.point.eq(
            s.at["col"] + log2(half), low=2**self.bits
        )
        by_word = p.sum("word", on_low, p.sum("col", on_tile, self.array).reshape(low=on_low.size, word=2 * half))
        return Flat(
            chunk=self,
            region=self.region,
            first=self.first,
            on_tile=on_tile.reshape(row=self.rows, high=self.along),
            on_low=on_low,
            on_word=on_word.reshape(word=2 * half),
            by_word=by_word,
        )


class Classed(once.Once):
    """The function must start from the words of the batches' programs."""

    def __init__(self, F):
        super().__init__(F)
        self.identities, self.narrowing, self.ranged = [], [], set()  # The second are a spec's (spec/COMPILER.md).

    # Facts

    def holds(self, a):
        """A tensor of words is 0."""
        self.still_open()
        self.F.rule(a) if a.reads else self.identities.extend([a] * bool(a.terms))

    @cache
    def secret(self, word, from_limbs=False):
        """A committed copy of some words. Products of it are the prover's work, and not the verifier's."""
        least, most = word.range
        on = self.ordered(spelled := self.size(word - least, most - least) + least)
        copy = Virtual(
            "copy",
            spelled,
            on,
            self.p.sum(self.F.buffer("copy", "field", on), self.values(spelled) if from_limbs else word.load(self.p)),
        )
        copy.most = word.most  # They are equal modulo the prime, and both are small.
        self.F.rule(rule := word - copy.definition)
        return self.p.note("secret", copy, word=word, rule=rule)

    def mask(self, n, axis=None):
        """The masks of a size, as a tensor on an axis without a room."""
        axis = axis or Axis(f"all{int(n)}", int(n), kept=True)
        mask = Told("mask", (axis,), None, 1)
        mask.array = self.p.sum(
            (axis,), *(self.raw(m).rename(i=axis) for m in sorted(masks_of(n), key=lambda m: m.name))
        )
        return self.p.note("masks", mask, n=n)

    @cache
    def raw(self, mask):
        return mask.words(self.p)

    def room(self, a, most):
        """What is switched off has nothing to show."""
        for unit in (x for x in a.axes if x.size == 1 and masks_of(x.size)):
            a = a * self.mask(unit.size, unit)
        return super().room(a, most)

    def pieces(self, w):
        return w.commitment.handle.long_rows.pieces[w.part] if w.tiled else [w]

    def within(self, a, least, most):
        """A range of whole runs of 2^16 is one of each piece."""
        if (
            isinstance(a, Weight)
            and len(pieces := self.pieces(a)) == 2
            and least <= 0 <= most
            and (least - LOW[0]) % 2**16 == (most - LOW[-1]) % 2**16 == 0
        ):
            self.sizes[a] = max(-least, most)
            for s, values in zip(pieces, (LOW, range(least - LOW[0] >> 16, (most >> 16) + 1))):
                s.file, s.commitment = a.file, a.commitment
                super().member(s, values)
            return
        super().within(a, least, most)

    def can_list(self, w, values):
        return not w.tiled or 0 in values and not self.pieces(w)[1:]

    def member(self, w, values, name=None):
        assert self.can_list(w, values), f"the padding of {w} isn't in its set"
        return super().member(w, values, name)

    def held(self, w):
        if isinstance(w, Chunk):
            return w.held(self.p)
        s = w if isinstance(w, Shape) else self.pieces(w)[0]
        return s.laid(self.p) if isinstance(s, Shape) else super().held(w)

    def values(self, a):
        return self.p.filled(super().values(a))

    def limbs(self, array, axes, count, width):
        """Advice fills its rooms."""
        w = super().limbs(
            array if type(array.buffer.n) is int else self.p.filled(array),
            [a.sized(int(a.size)) for a in axes],
            count,
            width,
        )
        on = tuple({a: a for a in axes if a.size > 1}.get(a, a) for a in w.axes)
        Weight.__init__(
            w, w.name, w.commitment, w.part, w.rows, w.columns, w.array.reshape(**sizes(on[w.array.per_card :]))
        )
        w.axes = on
        return w

    # The proof

    def entries(self):
        return sum(
            int((w.array if isinstance(w, Chunk) else self.held(w)).size)
            for members in self.members.values()
            for w in members
        )

    def prove(self):
        F, p = self.F, self.p
        with p.tag("words"):
            self.sizes[F.tie_words()["all"]] = 0  # Only what is read needs a range.
            checked = self.check_ranges()
        for c in (c for c in F.commitments if c in self.members):
            sets, self.members[c] = {w.name: own for w, own in self.members[c].items()}, {}
            for i, region in enumerate(c.handle.long_rows.regions):
                step = max(once.AT_ONCE // (2 * c.across), 1)
                for first in range(0, region.rows, step) if any(s.name in sets for s in region.shapes) else ():
                    self.members[c][Chunk(c, i, first, min(step, int(region.rows) - first), sets)] = None
        super().prove()
        with p.tag("words"):  # All before leans on these checks, and those of the first toss on those of the second.
            regions = [
                (c, region)
                for c in F.commitments
                if c is not F.words
                for region in c.handle.long_rows.regions
                if region.bits
            ]
            pages = {name: form for name, (*_, form) in p.told.at.items() if name.startswith("pages")}
            self.toss()
            for c, region in regions:
                self.check_tiles(c, region)
            self.check_pages(pages)
            for a in p.note("identities", self.identities):
                F.terms.join(a, {})
            with p.tag("spec"):
                for a in p.note("identities", self.narrowing) if self.narrowing else ():
                    F.terms.join(a, {})
            self.toss()
            for c, region in regions:
                self.check_labels(c, region)
            with p.tag("bits"):
                self.check_bits(pages)
        p.told.closed, F.part_of = checked, MappingProxyType(F.part_of)
        F.on_words = [
            [leaf.array.buffer.name for term in a.terms for leaf, _ in term.factors if isinstance(leaf, Told)]
            for a in self.identities + self.narrowing
        ]
        F.on_words += ([self.raw(mask).buffer.name for mask in pair] for pair in F.part_of.items())

    def tree(self, w, own, points):
        return (
            w.start(points, self.on_tiles(w.region, tuple((s, points[w.sets[s.name]]) for s in w.members())))
            if own is None
            else super().tree(w, own, points)
        )

    @cache
    def on_tiles(self, region, members):
        """Each tile's points, and whether it has any."""
        p, n = self.p, len(region.shapes) if region.bits else int(region.rows) * region.places
        x, used = p.zero(p.field("points", point=2, tile=n)), p.zero(p.field("used", tile=n))
        for s, points in members:
            first, count = (region.shapes.index(s), 1) if region.bits else (s.first, s.count)
            p.sum(x.slice("tile", first, count), points)
            p.sum(used.slice("tile", first, count))
        if region.bits:
            hot = region.labels(p)[0]
            x, used = p.sum("point tile", hot, x.rename(tile="tensor")), p.sum("tile", hot, used.rename(tile="tensor"))
        return x, used

    def side_by_side(self, shapes):
        """Chunks start at multiples of their rows' length."""
        return super().side_by_side(
            dict(sorted(shapes.items(), key=lambda x: -x[1]["col"] if isinstance(x[0], Chunk) else 0))
        )

    def hand_over(self, commitment, w, tree, claim):
        if isinstance(w, Chunk):
            return commitment.handle.flat.append(claim)
        super().hand_over(commitment, w, tree, claim)

    def pace(self):
        """A spec's rules may be many, so coins get further work where the last has paid out."""
        e, draw = self.e, self.e.coins

        def coins(*words, **axes):
            if e.rounds and e.rounds[-1][1]["joins"] * PRIME > JOINS * 2 ** e.rounds[-1][0]:
                self.toss()
            return draw(*words, **axes)

        e.coins = coins

    def toss(self):
        self.p.work(self.e.settings.work)
        self.e.count_round(self.e.settings.work)

    @cache
    def eq(self, n):
        return self.e.eq_coins(1, i=n)

    def check_labels(self, c, region):
        """A label's words and its first one-hot's total are bits, and e0 + e1 is 1 where the tensor has that bit, else 2."""
        p, e, (hot, number) = self.p, self.e, region.labels(self.p)
        on_tile, has = self.eq(hot.axes["tile"]).rename(i="tile"), [
            b < s.bits - region.bits for s in region.shapes for b in range(number.axes["bit"])
        ]
        coins = (
            e.coins(tensor=len(region.shapes)),
            e.coins(),
            e.coins(bit=number.axes["bit"], side=2),
            (on_bit := e.coins(bit=number.axes["bit"])),
        )
        p.note("labels", region, c=c.handle, coins=coins, on_tile=on_tile)
        for x, own in zip((hot, p.sum("tile", hot), number), coins):
            e.constant(x, x, own, on_tile)
            e.constant(x, own, on_tile, scale=-1)
        e.constant(number, on_bit, on_tile)
        e.constant(hot, p.sum("tensor", p.const(has, **coins[0].axes, **on_bit.axes), on_bit), on_tile)
        e.constant(p.sum("", on_bit), on_tile, scale=-2)

    def singles(self, **axes):
        return self.p.note("singles", self.e.coins(single=True, **axes))

    def check_tiles(self, c, region):
        """Each live tile of a tensor has one place."""
        p, e = self.p, self.e
        coefs, r = self.singles(tensor=len(region.shapes)), self.singles(
            round=max(s.bits for s in region.shapes) - region.bits
        )
        p.note("tiles", region, c=c.handle, coefs=coefs, r=r)
        e.risk("joins", r.size / once.PRIME)
        e.constant(region.on_tiles(p, coefs, r))
        for i, s in enumerate(region.shapes):
            live, outside = coefs.at(tensor=i), s.outside(region.bits)
            for a in (*s.places, *(a for a in s.w.axes if a not in s.places)):
                n = ceil_div(int(a.size), k := outside.get(a, int(a.size)))
                weights = [p.eq(r.slice("round", max(s.at[a] - region.bits, 0), log2(n)), i=n)] if n > 1 else []
                weights += [
                    self.raw(mask).substitute("i", i=(n, k)) for mask in sorted(masks_of(a.size), key=lambda m: m.name)
                ]
                live = p.sum("", live, *weights) if weights else live
            e.constant(live, scale=-1)

    def check_pages(self, forms):
        """Each live chunk has one page, and all other pages are blank."""
        p, e, most = self.p, self.e, max((bits for bits, *_ in forms.values()), default=0)
        r = forms and self.singles(round=most)
        eq = cache(lambda first, n: p.eq(r.slice("round", first, log2(n)), i=n))
        read = lambda masks: tuple(Mask.of(p.told, *form) for form in masks)

        @cache
        def sums(room, first, masks):
            masks = [*map(self.raw, masks)] or [p.const([1] * room, i=room)]
            return p.sum("", eq(first, room), *masks), p.sum("", *masks)

        for name, (bits, *pieces, (blank, *_)) in forms.items():
            e.risk("joins", bits / once.PRIME)
            coin, blank, count = e.coins(), eq(0, 2**bits).at(i=blank), p.told.at[name][1] // bits // 2
            x, own = p.words(name, p.told.runs[name], 1, page=count, bit=bits, side=2), r.slice(
                "round", 0, bits
            ).rename(round="bit")
            p.note("pages", name, coin=coin, r=r)
            factors = p.sum(
                p.sum("page bit", x.at(side=1), own),
                x.at(side=0),
                p.sum(p.sum("bit", own, scale=-1), add=True),
                add=True,
            )
            e.constant(coin, reduce(partial(p.sum, "page"), (factors.at(bit=b) for b in range(bits))))
            e.constant(coin, blank, scale=-count)
            for base, axes, switches in pieces:
                width, parts = sum(log2(room) for room, *_ in axes), [
                    sums(room, first, read(masks)) for room, first, masks in axes
                ]
                at, live = (
                    reduce(partial(p.sum, ""), (x[k] for x in parts), y)
                    for k, y in enumerate([eq(width, 2 ** (bits - width)).at(i=base >> width), blank])
                )
                on = reduce(partial(p.sum, ""), (self.raw(mask).at(i=0) for mask in read(switches)), coin)
                e.constant(on, at, scale=-1)
                e.constant(on, live)

    def check_ranges(self):
        """Words keep their limits. Returns the names of all words."""
        p, alike = self.p, defaultdict(list)
        labels = {
            f"{r.name}/{part}"
            for w in self.F.commitments
            for r in getattr(w.long_rows, "regions", ())
            if r.bits
            for part in ("tensor", "number")
        }
        for name, (_, n, limits, *_) in p.told.at.items():
            assert limits or name in labels or name.startswith("mask/"), f"{name} has no limits"
            alike[tuple(limits or ())] += [(name, n)] * bool(limits and limits[1] - limits[0] > 1)
        for limits, runs in filter(all, alike.items()):
            x, at = p.field("words", i=sum(n for _, n in runs)), 0
            for name, n in runs:
                p.copy(x.slice("i", at, n), p.words(name, p.told.runs[name], i=n))
                at += n
            self.within(self.F.given(Axis(f"words{at}", at, kept=True), x), *limits)
            self.F.in_field.update(
                rooms := [a for a, _ in self.F.waiting[-2:]]
            )  # These two are small, and add up to the range.
            p.note(
                "runs",
                x,
                names=[name for name, _ in runs],
                limits=limits,
                rooms=dict(zip([*self.advice.values()][-2:], rooms)),
            )
        return set(p.told.at)

    def check_bits(self, pages):
        """Masks are runs of ones, words with at most two values take one of them, and a page's label has one-hots."""

        def zero(kind, *factors):
            e.constant(*factors, *p.note("word_test", (e.coins(), self.eq(factors[0].size)), name=name, kind=kind))

        def less(x, c):
            return p.sum(p.sum(tuple(x.axes), x), scale=-c, add=True)

        p, e = self.p, self.e
        for name, (_, n, limits, *_) in p.told.at.items():
            if (mask := name.startswith("mask/")) or limits and limits[1] - limits[0] < 2:
                x = p.words(name, p.told.runs[name], i=n)
                zero("values", *(less(x, c) for c in {*(limits or (0, 1))}))
            if mask and n > 1:
                zero("first", x, less(x.at(i=0), 1))
                zero("run", x.slice("i", 1, n - 1), less(x.slice("i", 0, n - 1), 1))
            if name in pages:
                zero("sides", less(p.sum("i", x.split("i", i=n // 2, side=2)), 1))
        for part, whole in self.F.part_of.items():
            e.constant(self.raw(part), less(self.raw(whole), 1), p.note("part", e.coins(), part=part), scale=-1)
