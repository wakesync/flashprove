# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Weights in tiles (spec/HIDING.md, section 6). Where a tensor lies is the model's word, or public if its room is small."""

from copy import copy
from math import inf, prod

import numpy as np

from plan.cuts import weights_of
from plan.equation import Summand
from plan.program import Array, ceil_div, log2, round_up
from plan.rooms import Size, alive, coarse, held_by, is_roomy, masks_of, parts_of, piece_of, usual
from plan.running import Running
from plan.tensors import Axis, Leaf, Ones, Public, Term, sizes

FILL, MANY = 0.85, 8  # A tensor takes the largest tiles that it usually fills so well, and so many of.


def is_full(axis):
    return not is_roomy(axis.size) and axis.size & axis.size - 1 == 0


def cut_short(room, live):
    """The size of an axis past whose live part all is 0 without a mask."""
    return Size(room, live, parts=((frozenset(), room, live),))


class Shape:
    """How a tensor's entries part into card, places and words. The places' axes count from the lowest bit."""

    scale, digit = 1, 0  # A tensor of three digits is committed as two, of its lower two digits and of its third.

    def __init__(self, w, width, card):
        if "word" in w.axes:
            raise ValueError("in tiles the planner keeps the name word")
        self.name, self.digits = w.name, w.file.buffer.digits
        self.w, self.width, self.card, self.dead = w, width, w.card or card, any(not alive(a.size) for a in w.axes)
        w.tiled, steps = True, {a: alive(s) for a, s in w.file.strides.items()}
        w.shorten_line(width, 16 * width)
        rows, columns = (
            [a for a in axes if a.size > 1 and a != w.card] for axes in (w.axes[: len(w.axes) - len(w.line)], w.line)
        )
        self.columns, self.low, self.cut, self.high = columns[:], 1, None, None
        while columns and is_full(columns[-1]) and self.low * columns[-1].size <= width:
            self.low *= columns.pop().size
        if columns and self.low < width:  # Its low bits lie in a word.
            self.cut, fit = columns.pop(), width // self.low
            if self.cut.size > fit:
                self.high = Axis(self.cut + "^", coarse(self.cut.size, fit), kept=True)
                columns, steps[self.high] = [*columns, self.high], width
        self.above = columns  # the columns' axes among the places
        self.shared = (
            next((a for a in sorted(rows, key=lambda a: not a.is_card) if is_full(a) and a.size % card.size == 0), None)
            if not w.card
            else None
        )
        self.stride = 0
        if self.shared:  # Each card commits a run of it.
            self.share = Axis(self.shared + "~", self.shared.size // card.size, kept=True)
            rows[rows.index(self.shared)], steps[self.share] = self.share, steps[self.shared]
            self.stride = steps[self.shared] * self.share.size
        places = [a for a in reversed(rows + columns) if a.size > 1]
        self.places = sorted(
            places, key=lambda a: (not is_full(a), 0 if is_full(a) else -(usual(a.size) & -usual(a.size)))
        )
        self.steps, self.at, self.bits = steps, {}, 0
        for a in self.places:
            self.at[a], self.bits = self.bits, self.bits + log2(a.size)

    def pieces(self):
        if self.digits != 3:
            return [self]
        high, self.digits = copy(self), 2
        high.name, high.scale, high.digit, high.digits = self.name + "^", 2**16, 2, 1
        return [self, high]

    def outside(self, bits):
        """The axes that pass a tile of so many bits, each with the entries that one tile takes."""
        return {a: 2 ** max(bits - at, 0) for a, at in self.at.items() if at + log2(a.size) > bits}

    def tiles(self, bits, value):
        return prod(ceil_div(value(a.size), n) for a, n in self.outside(bits).items())

    def suits(self, bits):
        tiles = self.tiles(bits, usual)
        return tiles >= MANY and prod(usual(a.size) for a in self.places) >= FILL * tiles * 2**bits

    def lay(self, first, bits):
        """From this place on, tile after tile."""
        self.first, self.to, step = first, {a: 2**at for a, at in self.at.items()}, 2**bits
        for a, n in self.outside(bits).items():
            self.to[a], step = step // n, step * ceil_div(alive(a.size), n)

    def numbers(self, bits):
        """Of its tiles, in their order."""
        numbers = np.zeros(1 - self.dead, np.int64)
        for a, n in self.outside(bits).items():
            numbers = (numbers + (np.arange(ceil_div(alive(a.size), n))[:, None] << max(self.at[a] - bits, 0))).ravel()
        return numbers

    def laid(self, p):
        return lay(p, [self], self.first, {"row": Size(2**self.bits, self.count), "col": self.width})

    def weigh_words(self, p, on_word, out):
        """Large tensors are read where they lie."""
        if not (self.w.card and self.digits == self.w.file.buffer.digits and self.region.bits):
            return p.sum(
                Array(out.buffer, {"row": Size(2**self.bits, self.count)}, offset=self.first),
                on_word.rename(word="col"),
                self.laid(p),
            )
        for x, place in self.runs():
            axes = {a: n for a, n in x.axes.items() if a != "word"}
            p.sum(
                Array(out.buffer, axes, {a: self.to[a] for a in axes}, place),
                on_word.slice("word", 0, x.axes["word"]),
                x,
            )

    def runs(self):
        """The live entries as arrays on the places' axes and 'word', with the first place of each."""
        if self.dead:
            return
        length, sizes = self.low * alive(self.cut.size if self.cut else 1), {
            a: alive(a.size) for a in reversed(self.places)
        }
        whole, rest = divmod(length, self.width)
        for start, count, n in (0, whole, self.width), (whole, 1, rest):
            if count and n:
                axes = sizes | ({self.high: count} if self.high else {}) | {"word": n}
                steps = {a: self.steps.get(a, 1) for a in axes}
                yield Array(
                    self.w.file.buffer, axes, steps, start * self.width, self.stride
                ), self.first + start * self.to.get(self.high, 0)


class Region:
    """Rows of tiles of one size, or with bits = None of tensors at public places."""

    def __init__(self, name, bits, rows, shapes, places):
        self.name, self.bits, self.shapes, self.places, used = name, bits, shapes, places, 0
        for s in shapes if bits else sorted(shapes, key=lambda s: -s.bits):
            s.region = self
            s.lay(used, bits or s.bits)
            s.count = (s.tiles(bits, alive) * (not s.dead)) << bits if bits else 2**s.bits  # of places
            used += s.count
        if rows is None:
            rows = ceil_div(sum(s.tiles(bits, int) << bits for s in shapes) if bits else used, places)
        if used > rows * places:
            raise ValueError(f"{name} has room for {rows} rows, and needs {ceil_div(used, places)}")
        self.rows, self.used = cut_short(rows, ceil_div(used, places)), used

    def labels(self, p):
        """A one-hot of each tile's tensor, and one of each bit of its number. Where the tensor has no such bit, both words are 1."""
        count, most = int(self.rows) * self.places >> self.bits, max(s.bits for s in self.shapes) - self.bits
        hot, number = np.zeros((len(self.shapes), count), np.int8), np.ones((most, 2, count), np.int8)
        for i, s in enumerate(self.shapes):
            numbers, first = s.numbers(self.bits), s.first >> self.bits
            hot[i, first : first + numbers.size] = 1
            number[: s.bits - self.bits, :, first : first + numbers.size] = numbers >> np.arange(s.bits - self.bits)[
                :, None, None
            ] & 1 == [[0], [1]]
        return p.words(self.name + "/tensor", hot, 1, tensor=len(hot), tile=count), p.words(
            self.name + "/number", number, 1, bit=most, side=2, tile=count
        )

    def on_tiles(self, p, coefs, r):
        """The sum over tensors of their coefficient x eq(r, number) on their tiles. r starts at the numbers' first bit."""
        hot, number = self.labels(p)
        r = r.slice("round", 0, number.axes["bit"]).rename(round="bit")
        factors = p.sum(
            p.sum("bit tile", number.at(side=1), r),
            number.at(side=0),
            p.sum(p.sum("bit", r, scale=-1), add=True),
            add=True,
        )
        out = p.sum("tile", hot, coefs)
        for first in range(0, r.size, 5):
            out = p.sum("tile", out, *(factors.at(bit=b) for b in range(first, min(first + 5, r.size))))
        return out

    def summand(self, p, claims, point, by_place):
        """Takes the terms that the sum-check over the tensors' places left."""
        rows, last = self.rows, log2(self.places)
        if self.bits:
            coefs = p.zero(p.field("coefs", tensor=len(self.shapes)))
            for s, coef in claims:
                p.sum(coefs.at(tensor=self.shapes.index(s)), coef, add=True)
            on = self.on_tiles(p, coefs, point.r.slice("round", self.bits, point.r.size - self.bits))
            high, low = self.places >> self.bits, 2**self.bits
            weights = [on.reshape(row=rows, high=high), point.eq(0, low=low)]
        else:
            short = rows == 1 and self.places == 2**last
            low = 2 ** log2(self.used) if short else self.places
            on, high = p.zero(p.field("on places", i=int(rows) * low)), self.places // low
            for s, coef in claims:
                p.sum(on.slice("i", s.first, 2**s.bits), coef, point.eq(0, i=2**s.bits), add=True)
            weights = [on.reshape(row=rows, low=low), p.const([1] + [0] * (high - 1), high=high)]
        return Summand(
            [*weights, point.eq_card],
            [by_place.reshape(row=rows, high=high, low=low)],
            {"low": 0, "high": log2(low), "row": last},
        )


class Blocks:
    """Rows of a commitment, gathered from some arrays."""

    def __init__(self, regions, rows, width, only=None):
        self.axes, self.blocks, self.arrays, first = {"row": rows, "col": regions[0].places * width}, [], [], 0
        for region in regions:
            for s in only or region.shapes:
                for x, place in s.runs():
                    axes = [a for a, n in x.axes.items() if n > 1 or a == "word"]
                    self.blocks.append(
                        x.view(axes)
                        | {
                            "dims": [x.axes[a] for a in axes],
                            "at": (first + place) * width,
                            "to": [s.to[a] * width for a in axes[:-1]] + [1],
                            "digit": s.digit,
                            "digits": s.digits,
                        }
                    )
                    self.arrays.append(x)
            first += int(region.rows) * region.places

    def buffers(self):
        return list(dict.fromkeys(x.buffer for x in self.arrays))

    def part(self):
        return {"rows": self.axes["row"], "len": self.axes["col"], "blocks": self.blocks}


def most_digits(shapes):
    return Size(max(s.digits for s in shapes), max(alive(s.digits) for s in shapes))


def lay(p, shapes, first, axes):
    """These tensors' entries as their region has them, from this place on."""
    region, width = shapes[0].region, shapes[0].width
    out, part = p.ints("laid", most_digits(shapes), **axes), Blocks([region], int(region.rows), width, shapes)
    p.emit("lay", {"out": out.buffer.name, "parts": [part.part()], "from": first * width}, [part], [out], can="p")
    return out


class Tiles:
    """In place of LongRows. 'rooms' lists the tiles' bits, largest first, each with its rows, or None for all that the rooms can take."""

    def __init__(self, program, name, tensors, settings, rooms):
        self.p, self.width, self.across = program, settings.running_width, settings.weight_running // program.cards
        places, card = self.across // self.width, Axis("card", program.cards, is_card=True, kept=True)
        assert settings.across and settings.limbs == 1 and all(places % 2**b == 0 for b, _ in rooms)
        self.shapes, least = [Shape(w, self.width, card) for w in tensors], min((b for b, _ in rooms), default=inf)
        self.pieces = [s.pieces() if s.bits > least else [s] for s in self.shapes]
        self.shapes = sum(self.pieces, [])
        if len({s.name for s in self.shapes}) < len(self.shapes):
            raise ValueError(f"two tensors of {name} have one name")
        bits = [next((b for b, _ in rooms if s.suits(b)), least) if s.bits > least else None for s in self.shapes]
        self.regions = [
            Region(f"{name}/tiles{b}", b, rows, own, places)
            for b, rows in (*rooms, (None, None))
            if (own := [s for s, chosen in zip(self.shapes, bits) if chosen == b])
        ]
        self.parts = [Blocks(self.regions, round_up(sum(int(r.rows) for r in self.regions), program.cards), self.width)]

    def layout(self):
        return [
            (r.bits, int(r.rows), [(s.name, s.low, s.shared, {a: int(a.size) for a in s.places}) for s in r.shapes])
            for r in self.regions
        ], self.width

    def dealt(self):
        return self.p.ints(
            "dealt rows",
            most_digits(self.shapes),
            row=self.parts[0].axes["row"] // self.p.cards,
            col=self.p.cards * self.across,
        )

    def fill(self):
        return self.parts


class Claim:
    """A term on one tensor, with its public weights as factors on few axes."""

    def __init__(self, terms, claim):
        self.terms, self.term, (self.w, _), folder = terms, claim, claim.factors[0], terms.folder
        w, groups = self.w, []
        for has, factors in weights_of(claim):
            for other in [g for g in groups if g[0] & has or not g[0] | has]:
                groups.remove(other)
                has, factors = has | other[0], factors + other[1]
            groups.append((has, factors))
        on_rows = sum((factors for has, factors in groups if not has.intersection(w.line)), ())
        groups += [
            (frozenset([a]), ((Ones(a), (a,)),))
            for a in w.axes
            if not (is_full(a) or a.size == 1 or any(a in has for has, _ in groups))
        ]
        made = [
            (has, folder.evaluate([Term(1, factors)], tuple(a for a in w.axes if a in has))) for has, factors in groups
        ]
        for _, (x, variables) in made:
            held = held_by(x.array.buffer) if x.array else frozenset()
            if any(masks_of(a.size) - masks_of(sizes(w.axes).get(v)) - held for a, v in zip(x.axes, variables)):
                raise ValueError(f"a weight on {w} would lose its mask")
            terms.p.trusted.update(
                (x.array.buffer, m)
                for a, v in zip(x.axes, variables)
                for m in masks_of(a.size) - masks_of(sizes(w.axes).get(v))
            )
        self.rows, self.line = (
            [f for has, f in made if bool(has.intersection(w.line)) == side] for side in (False, True)
        )
        self.rows += [(Public((), claim.coef), ())] * (claim.coef != 1)
        # with what each stands for
        self.made = {
            Public((), array=mask.words(terms.p).at(i=0)): piece_of((frozenset([mask]), 1, mask.live))
            for a in w.axes
            if a.size == 1
            for mask in sorted(masks_of(a.size), key=lambda m: m.name)
        }
        self.rows += [(leaf, ()) for leaf in self.made]
        cut = (*w.axes[: bool(w.card)], *w.line)
        self.by_column = terms.array([Term(claim.coef, folder.reuse((claim.factors[0], *on_rows), cut))], cut)
        assert all(masks_of(self.by_column.axes[a]) >= masks_of(a.size) for a in w.line), "padding would be weighed"

    def summand(self, weights, array, card, at):
        axes, array = (*card, *sorted(at, key=at.get, reverse=True)), array.but(
            axes={a: n for a, n in array.axes.items() if a in at}
        )
        s = self.terms.summand(weights, [(Leaf("fold", axes, self.w.reads, array), axes)], axes, at)
        s.given, s.own = weights, at
        return s

    def over_columns(self, s):
        p, x, at, weights, bits = self.terms.p, self.by_column, {}, self.line, 0
        word = [a for a in s.columns if a not in s.above]
        if (missing := log2(s.width) - sum(log2(a.size) for a in word)) > 0:
            pad = Axis("pad", 2**missing, kept=True)
            x, word = p.zero(
                p.field("padded", x.per_card, **{pad: pad.size} | x.axes | {a: int(a.size) for a in word})
            ), [pad, *word]
            p.sum(x.at(pad=0), self.by_column, add=True)
            weights = [
                *((self.filled(leaf, axes) if s.cut in axes else leaf, axes) for leaf, axes in weights),
                (Public((pad,), [1] + [0] * (pad.size - 1)), (pad,)),
            ]
        for a in reversed([a for a in s.columns if a not in word] + word):
            at[a], bits = bits, bits + log2(a.size)
        self.first, self.at = self.summand(weights, x, self.w.axes[: bool(self.w.card)], at), at | {
            s.high: log2(s.width)
        }
        return self.first

    def filled(self, leaf, axes):
        array = self.terms.folder.view((leaf, axes), None)
        self.made[
            new := Public(
                axes, array=self.terms.p.filled(array.but(axes={a: a.size for a in self.w.axes if a in array.axes}))
            )
        ] = leaf
        return new

    def over_places(self, s, by_place):
        p, card, point = self.terms.p, s.card, self.first.point
        weights = (
            [self.shared(f, s) for f in self.rows]
            + [(Public((), array=self.first.coefs[0]), ())]
            + [(Public((), s.scale), ())] * bool(s.digit)
        )
        for a in s.above:
            weights.append((Public((a,), array=point.eq(self.at[a], i=int(a.size)).reshape(**{a: int(a.size)})), (a,)))
        if not s.shared:
            on_card = (
                point.eq_card if self.w.card else p.const([1] + [0] * (card.size - 1), card=card.size).by_card("card")
            )
            weights.append((Public((card,), array=on_card), (card,)))
        x = Array(
            by_place.buffer,
            {a: a.size for a in reversed(s.places)},
            {a: Size(2 ** s.at[a], s.to[a]) for a in s.places},
            Size(1, s.first),
        )
        return self.summand(weights, x, (card,), s.at)

    def shared(self, factor, s):
        leaf, axes = factor
        if s.shared not in axes or leaf.card:
            return leaf, tuple(s.card if a == s.shared else a for a in axes)
        array = self.terms.folder.view(factor, None).substitute(
            s.shared, 0, s.share.size, **{s.share: (s.share.size, 1)}
        )
        axes = (s.card, *(s.share if a == s.shared else a for a in axes if a.size > 1))
        return Public(axes, array=array), axes


class TiledFold(Running):
    def reduce(self, closing, sheet):
        """Sum-checks over the tensors' columns and places leave all claims at one point. A third, over the rows' places, reads the labels."""
        e, p, plain = self.e, self.p, [c for c in closing if not isinstance(c.long_rows, Tiles)]
        if plain == closing:
            return (yield from super().reduce(closing, sheet))
        every, closing = closing, [c for c in closing if c not in plain]
        with p.tag("weights"):
            if not self.folded:
                self.start(closing[0])
            places = self.places // p.cards
            claims = [(claim, s) for c in closing for claim in c.claims for s in c.long_rows.pieces[claim.w.part]]
            regions = [region for c in closing for region in c.long_rows.regions]
            (old, others), flat = self.column_summands(plain), {
                Summand([x.on_word], [x.by_word]): x for c in closing for x in c.flat
            }
            assert old or claims or flat, "the first tree needs a claim"
            summands = sum(others, old) + [*flat] + [claim.over_columns(s) for claim, s in claims if not s.digit]
            step = p.note("tiled_columns", dict(zip(plain, others)), closing=closing, old=old, claims=claims, flat=flat)
            first = e.sumcheck(summands, least=log2(self.body.axes["word"]))
            self.on_word = first.eq(0, word=self.body.axes["word"])
            by_place = {region: p.zero(p.field("by place", True, row=region.rows, place=places)) for region in regions}
            for s in (s for region in regions for s in region.shapes):
                s.weigh_words(p, self.on_word, by_place[s.region])
            summands = [claim.over_places(s, by_place[s.region]) for claim, s in claims]
            p.note("tiled_places", step, summands=summands)
            claimed = dict.fromkeys(s.region for _, s in claims)
            point = claims and e.sumcheck(
                summands, least=max(s.bits for region in claimed for s in region.shapes) + log2(p.cards)
            )
            for (_, s), written in zip(claims, p.lines[-1].fields.get("summands", ()), strict=True):
                for dim in written["dims"][: s.dead]:
                    dim["n"] = Size(dim["n"], 0, parts=parts_of(dim["n"]))
            new = {
                region.summand(
                    p,
                    [(s, x.coefs[0]) for (_, s), x in zip(claims, summands) if s.region is region],
                    point,
                    by_place[region],
                ): (region, 0, None)
                for region in claimed
            }
            for s, x in flat.items():
                rows = (
                    by_place[x.region]
                    .slice("row", x.first, x.on_tile.axes["row"])
                    .split("place", high=x.on_tile.axes["high"], low=x.on_low.size)
                )
                at = {"low": 0, "high": log2(x.on_low.size), "row": log2(places)}
                new[Summand([p.sum("row high", x.on_tile, s.coefs[0], s.eq_card), x.on_low], [rows], at)] = (
                    x.region,
                    x.first,
                    x,
                )
            others = [e.place_summand(c, summands, self.on_word, places) for c, summands in zip(plain, others)]
            old = [self.old_places(s) for s in old]
        p.note("tiled_rows", step, new=new, others=others, old=old)
        yield [*new, *others, *old]

        point, self.last = [*new, *old][0].point, old
        self.on_place = point.eq(0, place=places)
        self.own_places = p.sum("place", point.eq_card, self.on_place)
        for c in closing:
            values, weights, first = (
                *(
                    p.zero(p.field(name, each, row=c.rows * p.cards))
                    for name, each in (("values", True), ("on rows", False))
                ),
                0,
            )
            for region in c.long_rows.regions:
                p.sum(values.slice("row", first, region.rows), self.own_places, by_place[region])
                for s, start, rows in (
                    (s, start, int(s.sizes["row"])) for s, (own, start, _) in new.items() if own is region
                ):
                    p.sum(
                        weights.slice("row", first + start, rows),
                        s.coefs[0],
                        point.eq(log2(places), row=rows),
                        add=True,
                    )
                first += int(region.rows)
            c.values, c.claims, c.flat = p.spread(sheet.add(row=c.rows), values), [], []
            c.terms = [(c.values, weights.share("row", p.cards))]
        for c, s in zip(plain, others):
            self.row_values(c, s, sheet)
        self.valued = every
        p.note("weight_values", step, values={c: c.values for c in every})
