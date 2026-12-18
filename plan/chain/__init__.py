# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Implicit sums, and the run that proves them (spec/LONG.md). CHAIN.md shows their use."""

import math
from dataclasses import dataclass
from types import SimpleNamespace

import numpy as np

from plan import function
from plan.chain import long
from plan.chain.carry import ChainTerms
from plan.equation import Summand
from plan.chain.folded import POINTS, TAIL, Trees, exponents
from plan.chain.g127 import ORDER, Lines, Third
from plan.chain.net import Net, Sums
from plan.program import PRIME, ceil_div, log2, round_up
from plan.tensors import Axis, Implicit, Leaf, Map, Part, among, flat, size

LIMB, LIMBS = 42, 3  # of u
RUN = 64  # labels that lie together on a card
LEAF_PRICE = 100  # for a leaf of a folded tree


@dataclass(frozen=True)
class Settings:
    page: int = 2**18  # places
    slots: int = 0  # of a line, if there are lines
    buckets: int = 1289
    trials: int = 10
    items: int = 16
    order_work: int = 28
    shift_work: int = 25
    stretch: int = 8  # A folded tree has at least so many leaves for each coefficient,
    leaf_bits: int = 104  # and its positions miss with chance at most 2^-104.
    leaf_work: int = 28
    round_bits: float = 123.5  # of all rounds together, with their work
    work: int = 13  # in G
    late_work: int = 13  # in late sum-checks
    again: tuple = (0, 0)  # The last so many lots don't keep their u, and their e, between uses.
    parks: bool = True  # They wait on the host, or else are made anew.
    lends: bool = False  # Y lends its room to e, and is made anew when that goes.
    root_columns: int = 42_000_000  # of Y, on a card


LINES = dict(slots=23, buckets=251, trials=16, items=8, shift_work=20)
TOY = dict(
    page=2**9,
    buckets=17,
    trials=8,
    items=8,
    order_work=3,
    shift_work=3,
    stretch=1,
    leaf_bits=12,
    leaf_work=3,
    work=2,
    late_work=4,
    root_columns=2**8,
)
RARE = dict(round_bits=125, work=18, late_work=20, buckets=2053, leaf_bits=108)
THICK = dict(advice=False, tape="", index_lines=())  # parts of the protocol that the chain doesn't take


class Function(function.Function):
    def __init__(
        self,
        name,
        cards=1,
        toy=True,
        config=None,
        chain=None,
        balance=False,
        writers=(long.Program, long.Engine),
        **options,
    ):
        thick = {"index_lines": ()} if (config or {}).get("thin") else THICK
        super().__init__(
            name, cards, toy, config, balance=balance, writers=writers, **thick | options | {"exact": True}
        )
        self.chain = Settings(**(TOY if toy else LINES if "slots" in (chain or {}) else {}) | (chain or {}))
        self.late, self.G = self.plan and ChainTerms(self, balance), Lines(self.program)
        self.regions = []
        if self.plan:
            self.engine.advice = self.engine.advice and long.TwoPages(self.engine)


class Sum(Implicit):
    """Residues under each prime, which the step .make writes to .array. Its integers count units."""

    prime, load = 0, Part.load


class States(Leaf):
    """Those of a table's one-hot field, on a last axis. Only the kernel's statement reads it."""

    def __init__(self, t, field):
        self.field_of, self.state = (t, t.fields[field]), Axis(f"{field}_state", len(t.fields[field]) + 1, kept=True)
        super().__init__(f"{t}/{field} states", (*t.axes, self.state), [t])


def tied(source, target, first=0, added=False):
    """1 where the number on target is first plus that on source, or plus the indices on source. The same holds."""
    plain = not (first or added) and size(flat(source)) == size(flat(target))
    link = Map(flat(source), flat(target), np.arange(size(flat(source))) if plain else None)
    link.is_tie, link.added = 1 + first, added
    return link


class Region:
    """A layer's pairs."""

    handle = None  # It closes like weights, but has no commitment.
    keys = None  # the sum of c v / v_unit, if a table holds it
    copied = ()  # held tables that each card has, and that a bounding rule makes equal
    totals = ("total",)

    def __init__(self, F, name, held, g, tokens, heads, features, v, v_unit, others=()):
        self.F, self.name, self.held, self.g, self.v, self.v_unit = F, name, held, g, v, v_unit
        self.tokens, self.heads, self.features = map(flat, (tokens, heads, features))
        self.carried, self.others = None, others
        F.regions.append(self)

    def __repr__(self):
        return self.name

    def squares(self, outer=0, diagonal=True):
        """For statement() (plan/moves/chain/pairs.py). The first so many axes of tokens are outer, and band and block count within the others.
        It has the keys' axes, 1 where band and block hold the row and the key (.both), where the outer axes agree (.same), and at later keys of a row's block.
        """
        keys, n = (
            tuple(Axis("key_" + a, a.size, a.is_card, kept=True) for a in self.tokens),
            size(self.tokens[outer:]) // self.g,
        )
        band, m, block, j = function.axes(band=n, m=self.g, block=n, j=self.g)
        both, same = tied(self.tokens[outer:], (band, m)) * tied(keys[outer:], (block, j)), math.prod(
            map(tied, self.tokens[:outer], keys)
        )
        later = diagonal and (
            same * both * tied(band, block) * self.F.public((m, j), np.triu(np.ones((self.g, self.g), int), 1))
        ).sum(band, m, block, j)
        below = self.F.public((band, block), np.tri(n, dtype=int))
        return SimpleNamespace(
            keys=keys,
            outer=outer,
            square=(band, block),
            both=both.sum(m, j),
            same=same,
            below=below,
            later=later,
            cell=both,
            within=(m, j),
        )

    def total(self, unit, bits):
        return self.implicit("total", (), unit, bits)

    def other(self, unit, bits):
        """The total of a second curve."""
        self.totals = "total", "other"
        return self.implicit("other", (), unit, bits)

    def mix(self, unit, bits):
        return self.implicit("mix", self.features, unit * self.v_unit, bits)

    def implicit(self, name, features, unit, bits):
        rows = self.tokens + self.heads
        leaf = Sum(
            f"{self.name}/{name}",
            rows + features,
            [self, *self.held, *self.others],
            function.new_array(self.F.program, "field", name, rows + features),
        )
        leaf.groups, leaf.region, leaf.kind, leaf.unit, leaf.bits = [rows, features], self, name, unit, bits
        self.F.parts.append(leaf)
        return leaf


@dataclass
class Push:
    X: object  # labels, a multiple of 64 x the cards; or a list, with those of each class
    lift: int
    D: int  # the largest label plus lift
    classes: int = 1
    phi: object = None  # of an earlier push, on this one's table
    back: int = 1  # That push is so many before this one.

    def __post_init__(self):
        self.lengths = self.X if isinstance(self.X, list) else [self.X] * self.classes
        self.entries = sum(self.lengths)
        assert (
            self.lift >= 1 and max(self.lengths) - 1 + self.lift <= self.D
        ), "every entry's factor must read the round's coin"


class Lot:
    def __init__(self, p, number, first, pages, units, key, parts):
        self.p, self.number, self.first, self.pages, self.units, self.key, self.parts = (
            p,
            number,
            first,
            pages,
            units,
            key,
            parts,
        )

    def new(self, kind, name, digits=None, part=None, **axes):
        """A buffer with a run for each unit."""
        first, count = part or (0, self.units)
        out = self.p.new(kind, name, True, digits, unit=count, **axes)
        out.buffer.units = [out.size // count, self.key] + [first] * bool(first)
        return out

    def ints(self, name, digits, **axes):
        return self.new("int", name, digits, **axes)

    def elements(self, name, part=None, **axes):
        return self.new("g127", name, None, part, **axes)


def digits_for(most):
    return next(d for d in range(1, 16) if most <= 127 * (256**d - 1) // 255)


def leaf_bits(n, k):
    """What a leaf of a folded tree gives (Guruswami and Rudra 2008, section 4, with five shifts and 12 windows)."""

    def least_degree(r):
        def monomials(D):
            return sum(math.comb(b + 4, 4) * (D - (k - 1) * b + 1) for b in range(D // (k - 1) + 1))

        low, high = 0, 2**12 * (k - 1) - 1
        if monomials(high) <= 12 * n * math.comb(r + 5, 6):
            return math.inf
        while high - low > 1:
            low, high = (
                (low, (low + high) // 2)
                if monomials((low + high) // 2) > 12 * n * math.comb(r + 5, 6)
                else ((low + high) // 2, high)
            )
        return high

    return max(-math.log2(least_degree(r) / (12 * r * n)) for r in (1, 2, 4, 16, 64, 256))


def folded_code(k, settings, byte_price):
    """The leaves, the positions and the bits that each gives."""
    least = log2(max(256, settings.stretch * k))
    codes = [
        (2**i, math.ceil(settings.leaf_bits / (bits := leaf_bits(2**i, k))), bits) for i in range(least, least + 4)
    ]
    return min(codes, key=lambda c: LEAF_PRICE * c[0] + byte_price * c[1] * (160 + 32 * math.log2(c[0] / c[1])))


class Run:
    """A function's subclass supplies the calls."""

    leaving = None
    takes_at_once = False  # whether a lot's states are taken before the next lot begins

    def __init__(self, F, hi, lo, pushes, groups, layers=None, second=None):
        """A group is (its key, the band and the block of each tile, the pages of a lot, the seats of a part).
        A second curve has its hi and lo on the pieces behind the first's."""
        self.F, self.p, self.G, self.pushes = F, F.program, F.G, pushes
        self.g = g = self.regions[0].g
        for r in self.regions:
            r.run = self
        self.curves, cards, s = [(hi, lo)] + [second] * bool(second), F.card.size, F.chain
        if second and len(second[1]) != len(lo):
            raise ValueError("the curves' pieces differ in length")
        lo = [x for _, lows in self.curves for x in lows]
        self.layers, self.seats = layers or len(self.regions), size(self.regions[0].heads) // cards
        self.units, self.per_page, self.tokens = self.seats * self.layers, s.page // g, size(self.regions[0].tokens)
        assert (
            g == 2 ** log2(g) and all(a.size == 2 ** log2(a.size) for a in self.regions[0].tokens) and max(lo) < 2**12
        )
        self.lots, tiles, page = [], [], 0
        for key, bands, blocks, pages, seats in groups:
            count, parts = ceil_div(len(bands), self.per_page), [
                (i * self.layers, min(seats, self.seats - i) * self.layers) for i in range(0, self.seats, seats)
            ]
            tiles.append(
                np.pad(
                    np.stack([bands, blocks, np.ones_like(bands)]), ((0, 0), (0, count * self.per_page - len(bands)))
                )
            )
            for first in range(0, count, pages):
                self.lots.append(
                    Lot(self.p, len(self.lots), page + first, min(pages, count - first), self.units, key, parts)
                )
            page += count
        self.pages, (self.band_of, self.block_of, self.exists) = page, np.concatenate(tiles, 1)
        self.u_most = g * max(lo) << LIMB
        self.e_most = (
            g * sum(max(x.lengths) + x.lift + x.classes + max(x.phi if x.phi is not None else [0]) for x in pushes)
            << 64
        )
        assert self.u_most * s.page * 2 < 2**96 and self.e_most * s.page * 2 < 2**120
        if sum(len(hi) * len(self.curves[0][1]) for hi, _ in self.curves) > pushes[0].lengths[0]:
            raise ValueError("the curves are longer than class 0 of the first push")
        if (
            any(len(x.phi) != x.entries or min(x.phi) < 0 for x in pushes[1:])
            or min(lo) < 0
            or pushes[0].phi is not None
        ):
            raise ValueError("phi needs a value for each entry, and neither phi nor lo may be negative")

    @property
    def regions(self):
        return self.F.regions

    def cells(self, lot, name, ks, most):
        return lot.ints(name, digits_for(most), k=ks, page=lot.pages, place=self.F.chain.page)

    def make(self, write, lot, given, out):
        write(lot, given, out)
        self.let_go()
        if lot.number >= len(self.lots) - self.F.chain.again[write == self.write_e]:
            if self.F.chain.parks:
                self.leaving = out
                return self.p.park(out)
            with self.p.recipe():
                write(lot, given, out)

    def let_go(self):
        """A lot goes to the host while the next is made."""
        if x := self.leaving:
            self.p.call("await", writes={"out": x})
            self.leaving = None
            self.p.drop(x)

    def used(self, x):
        if x.buffer in self.p.recipes and not (self.leaving and x.buffer is self.leaving.buffer):
            self.p.drop(x)

    def in_turn(self, arrays):
        """These come to be read one after the other. Each that is parked sets out while the one before is read."""
        self.let_go()
        parked = [self.F.chain.parks and x.buffer in self.p.recipes for x in arrays]
        for i, x in enumerate(arrays):
            for j in range(i and i + 1, min(i + 2, len(arrays))):
                if parked[j]:
                    self.p.bring(arrays[j])
            if parked[i]:
                self.p.call("await", writes={"out": x})
            yield x
            self.used(x)

    def of_lot(self, array, lot):
        """From an axis of all tiles."""
        return array.slice("tile", lot.first * self.per_page, lot.pages * self.per_page).split(
            "tile", page=lot.pages, tile=self.per_page
        )

    def prove(self, *tables):
        """Steps 1 to 7. The tables tick with the prime. Returns two tables that must still tick."""
        F, p = self.F, self.p
        if not F.plan:
            return F.tick(*tables, open=self.regions) or []
        engine, F.late.run = F.engine, self
        for r in self.regions:  # Some may be younger than the run.
            r.run = self
        p.header["config"] = p.header["config"] | {"chain": [x.D + x.classes for x in self.pushes]}  # for the audit
        with F.tag("prime"):
            F.tick(*tables, open=self.regions)
        self.after_prime()
        levels = 2 * (17 + 10) * sum(len(lot.parts) for lot in self.lots)
        E = self.E = Third(engine, F.chain.work, round_up(levels * 130 + 1024, 32 * p.cards))
        p.note("third", E, run=self)
        with F.tag("sums"):
            S = Sums(F, Net(F, F.chain.page), self.u, 96, self.in_turn)
            F.freeze_hashed([S.table])
            first_root = engine.waiting_root([S.table.handle], [E.own_pool.buffer])
            engine.term(self.U, S.join([[a] for a in self.on_rows]).share("place", p.cards))
            self.joined = True
            if not engine.advice:
                engine.kept.clear()
        with F.tag("starts"):
            on_bits, betas = self.starts(S)
        with F.tag("rounds"):
            tables = self.rounds()
        with F.tag("tables"):
            on_pairs, roots = self.open_tables(tables)
        with F.tag("ends"):
            S2, Y, second_root = self.hash_ends()
            for lot in self.lots:
                bits, weights = S2.power_rule(E, lot, Y[lot.number], self.twos)
                on_bits.append(bits)
                betas[lot.number] += weights
        with F.tag("switch"):
            on_pairs += self.merge_places(Y, betas)
            c, on_sums = self.merge_bits(on_bits, {S: first_root, S2: second_root})
            on_pairs.append((first_root, E.own_pool.buffer, 0, {"dense": E.on_pool.share("i", p.cards)}))
            E.switch([(self.G.const([2**b for b in range(127)] + [0], bit=128), on_pairs), (c, on_sums)])
            for root in {first_root, second_root, *roots, *self.Y_roots.values()}:
                root.wait.done = True
            engine.commit_root([], engine.fold_roots())
        for r in self.regions:
            r.last = S2.table  # for the audit
        return [S.table, S2.table]

    def after_prime(self):
        pass

    # Steps 1 and 2, in late lines

    def late_steps(self, terms):
        p, late, F = self.p, terms.engine, self.F
        with p.tag("folds"):
            summands = [terms.take_back(r) for r in self.regions]
            late.sumcheck(summands)
            counts = [len(hi) for hi, _ in self.curves]
            with p.at_once(F.engine.advice):  # while their prime lasts
                on_m = summands[0].eq("m")
            his = [
                p.const([0] * sum(counts[:i]) + list(hi) + [0] * sum(counts[i + 1 :]), j=sum(counts))
                for i, (hi, _) in enumerate(self.curves)
            ]
            with p.at_once(F.engine.advice and not his[1:]):
                self.limbs, *others = [self.cut(p.sum("m j", on_m, hi)) for hi in his]
        likely = (
            self.u_most * 99 // 100 if self.g >= 256 else self.u_most
        )  # More takes nearly all limbs at their top. That is rare by a heuristic alone, and the proof then fails.
        self.u = [self.cells(lot, "u", LIMBS, likely) for lot in self.lots]

        with p.tag("keys"):
            on_band, W = (
                p.field(name, True, seat=self.seats, layer=self.layers, **{axis: n})
                for name, axis, n in [("weights", "band", self.tokens // self.g), ("W", "key", self.tokens)]
            )
            on_other = others and p.field("weights", layer=self.layers)
            for i, (r, s) in enumerate(zip(self.regions, summands)):
                if len(r.totals) != len(self.curves):
                    raise ValueError("a total has no curve")
                c0, c = late.reduced(r.carried.c0), not r.keys and late.reduced(r.carried.c)
                if others:
                    p.copy(on_other.at(layer=i), c0.at(i=1))
                c0 = c0.at(i=0)
                p.sum(on_band.at(layer=i), s.coefs[0], self.by_seat(late.reduced(r.carried.a)))
                r.W = F.given((), c0) + (r.keys or (F.given(r.features, c) * r.v / r.v_unit).sum(r.features))
                among(r.tokens + r.heads, r.W.axes)
                self.write_W(r, terms, W.at(layer=i))
            band, block = (p.const(x, "list", tile=len(x)) for x in (self.band_of, self.block_of))
            on_band = on_band.reshape(unit=self.units, band=self.tokens // self.g)
            on_tile = p.copy("unit tile", on_band.take("band", band))
            on_limb, by_key = p.const([2 ** (LIMB * k) for k in range(LIMBS)], k=LIMBS), p.zero(
                p.field("by key", True, unit=self.units, block=self.tokens // self.g, key=self.g)
            )
            tiled = [u.split("place", tile=self.per_page, key=self.g) for u in self.u]
            if not others:
                for lot, u, whole in zip(self.lots, tiled, self.u):
                    self.make(self.write_u, lot, self.limbs, whole)
                    p.sum(
                        by_key.take("block", self.of_lot(block, lot)), self.of_lot(on_tile, lot), on_limb, u, add=True
                    )
                    self.used(u)
                p.note("keys", self, s=(s := Summand([], [by_key.reshape(**W.axes), W])), t=None)
                late.sumcheck([s])
                weight = [s.coefs[0]]
            else:  # Each curve has its own fold. Then one u serves both.
                folds = by_key, p.zero(p.field("by key", True, **by_key.axes))
                for lot in self.lots:
                    for fold, u in zip(folds, self.write_us(lot, (self.limbs, *others))):
                        p.sum(
                            fold.take("block", self.of_lot(block, lot)),
                            self.of_lot(on_tile, lot),
                            on_limb,
                            u.split("place", tile=self.per_page, key=self.g),
                            add=True,
                        )
                p.note(
                    "keys",
                    self,
                    s=(s := Summand([], [by_key.reshape(**W.axes), W])),
                    t=(t := Summand([], [folds[1].reshape(**W.axes), on_other], s.at)),
                )
                late.sumcheck([s, t])  # on_other is masked too, so that both folds leave with plain coins.
                late.constant(t.coefs[1], t.eq("layer"), on_other)
                with p.at_once(F.engine.advice):
                    self.limbs, weight = (
                        self.cut(p.sum(p.sum("m j", on_m, his[0], s.coefs[0]), on_m, his[1], t.coefs[0], add=True)),
                        [],
                    )
                for lot, u in zip(self.lots, self.u):
                    self.make(self.write_u, lot, self.limbs, u)
                    self.used(u)
            age, on_key, on_block = (
                late.age,
                s.point.eq(s.at["key"], key=self.g),
                s.point.eq(s.at["key"] + log2(self.g), block=self.tokens // self.g),
            )

        with p.tag("tiles"):
            on_unit = p.sum("seat layer", *weight, s.eq_card, s.eq("seat"), s.eq("layer")).reshape(unit=self.units)
            at = {
                "tile": 0,
                "page": log2(self.per_page),
                "unit": log2(self.per_page) + max(log2(lot.pages) for lot in self.lots),
            }
            bands, blocks = (
                [on.take(axis, self.of_lot(x, lot)) for lot in self.lots]
                for on, axis, x in ((on_band, "band", band), (on_block, "block", block))
            )
            weights = [] if F.engine.advice else [p.sum("unit page tile", on_unit, a, b) for a, b in zip(bands, blocks)]
            folds = [p.sum("unit page tile", on_limb, on_key, u) for u in self.in_turn(tiled)]
            if F.engine.advice:  # Units and bands go first, so that no weight has both units and tiles.
                by_band = p.zero(p.field("by band", True, **on_band.axes))
                for lot, fold, on in zip(self.lots, folds, blocks):
                    p.sum(by_band.take("band", self.of_lot(band, lot)), on, fold, add=True)
                first = Summand([p.sum("unit band", on_unit, on_band)], [by_band])
                p.note("tiles_first", self, first=first)
                late.sumcheck([first])
                on_card, on_unit, on_band = p.sum("", first.coefs[0], first.eq_card), first.eq("unit"), first.eq("band")
                summands = [
                    Summand(
                        [on_card, p.sum("page tile", on_band.take("band", self.of_lot(band, lot)), on)],
                        [p.sum("page tile", on_unit, fold)],
                        at,
                    )
                    for lot, fold, on in zip(self.lots, folds, blocks)
                ]
            else:
                summands = [Summand([w], [fold], at) for w, fold in zip(weights, folds)]
            p.note("tiles", self, summands=summands)
            late.sumcheck(summands)
            p.note("cells_left", self)
            on_place = p.sum("tile key", summands[0].eq("tile"), on_key).reshape(place=F.chain.page)
            on_rows = [
                p.sum(
                    "unit k page",
                    x.coefs[0],
                    x.eq_card,
                    on_unit if F.engine.advice else x.eq("unit"),
                    x.eq("page"),
                    on_limb,
                )
                for x in summands
            ]
            late.claim_cells(self.u, on_rows, on_place, self.u_most, self.in_turn, self.fold_u)

        on_head = p.sum(
            "seat card",
            s.coefs[1],
            late.since.at(age=age),
            s.eq("seat"),
            s.point.eq(s.r.size - log2(p.cards), card=p.cards),
        )
        for i, r in enumerate(self.regions):
            first, on_layer = s.at["key"], s.point.eq(s.at["layer"], i=self.layers)
            given = [point := F.given(r.heads, p.sum("seat card", on_head, *[on_layer.at(i=i)] * (self.layers > 1)))]
            for axis in reversed(r.tokens):
                given.append(F.given(axis, s.point.eq(first, i=axis.size)))
                point, first = point * given[-1], first + log2(axis.size)
            p.note("claim_on_W", r, given=given)
            terms.add((point * r.W).sum(point.axes).terms)

    def write_us(self, lot, limbs):
        """Yields a u for each curve. A function may write them in one call."""
        for own in limbs:
            self.write_u(lot, own, u := self.cells(lot, "u", LIMBS, self.u_most))
            yield u

    def cut(self, products):
        p = self.p
        bits, limbs = self.G.tobits(products), p.field("limbs", k=LIMBS, **products.axes)
        for k in range(LIMBS):
            p.copy(
                limbs.at(k=k),
                p.bitweights(bits, p.const([2 ** (i - LIMB * k) if i // LIMB == k else 0 for i in range(128)])),
            )
        return limbs

    def by_seat(self, array):
        """Head i lies on card i mod cards."""
        return array.split("head", seat=self.seats, card=self.p.cards).by_card("card")

    def write_W(self, r, terms, out):
        own = terms.evaluate(r.W, r.tokens + r.heads)
        whole = self.p.field("W", key=size(r.tokens), head=size(r.heads))
        self.p.copy(
            whole.share("key", self.p.cards), own.reshape(key=size(r.tokens) // self.p.cards, head=size(r.heads))
        )
        self.p.copy(out, self.by_seat(whole))

    def fold_u(self, on_rows, on_place):
        """The closing has left these weights on u, modulo p."""

        def lay(sheet):
            with p.tag("U"):
                fold = p.zero(p.field("U", True, **on_place.axes))
                for u, a in zip(self.in_turn(self.u), on_rows):
                    p.sum(fold, a, u, add=True)
                self.U = p.spread(sheet.add(place=fold.size // p.cards), fold)
            if engine.advice:
                return ride
            return lambda: (engine.term(self.U, on_place.share("place", p.cards)), p.note("fold_u", self))

        def ride():
            def then_open():
                yield []
                engine.kept.clear()

            words = p.sum("i", self.U.rename(place="i"))
            p.note("fold_u_words", self, words=words)
            engine.advice.claim_words(words, on_place.share("place", p.cards).rename(place="i"), [self.U])
            engine.advice.riders.append(then_open())

        p, self.on_rows, engine, self.joined = self.p, on_rows, self.F.engine, False
        engine.with_C.append(lay)
        if engine.advice:  # Its weights come with the sums' join, and when U is opened.
            engine.advice.page.awaits.append(lambda: not self.joined)

    # Step 3

    def starts(self, S):
        G, E, logs = self.G, self.E, self.p.field("logs", k=LIMBS, h=2)
        self.two_logs = self.p.const([1, 0, 0, 1], k=2, h=2)
        self.twos = G.power("k", G.const(2), self.p.const([1, 2**64], k=2))
        E.work(E.settings.work)
        E.risk("bases", 1 / PRIME)
        self.bases = G.power("k", self.twos.rename(k="h"), exponents(self.p, logs))
        self.p.note("bases", self, sums=S)
        self.p.work(E.settings.work)
        E.count_round(E.settings.work)
        on_bits, betas, self.states = [], [], []
        for u, lot in zip(self.in_turn(self.u), self.lots):
            starts = G.power(lot.elements("starts", page=lot.pages, place=u.axes["place"]), self.bases, u, logs)
            bits, weights = S.power_rule(E, lot, {part: starts.slice("unit", *part) for part in lot.parts}, self.bases)
            self.states.append(lot.elements("states", page=lot.pages, place=u.axes["place"]))
            for part, on_page, on_place in weights:
                G.sum(
                    self.states[-1].slice("unit", *part),
                    G.sum("unit page", *on_page),
                    on_place,
                    starts.slice("unit", *part),
                )
            on_bits.append(bits)
            betas.append(weights)
            if self.takes_at_once:
                self.take(lot, self.states[-1])
        for lot, states in zip(
            self.lots, self.states * (not self.takes_at_once)
        ):  # Only now is there room for a second copy.
            self.take(lot, states)
        self.p.note("states", self)
        return on_bits, betas

    # Steps 4 and 5

    def rounds(self):
        F, p, G, engine, g, cards = self.F, self.p, self.G, self.F.engine, self.g, self.p.cards
        self.t, tables = p.zero(p.field("t", m=g, push=len(self.pushes), which=2, h=2)), []
        z = self.z = G.sum(G.field("z", m=g, push=len(self.pushes), which=2))
        roots = sum(
            math.sqrt((x.D + x.classes) / ORDER) for x in self.pushes
        )  # The least work gives each push a share like its root's.
        for i, x in enumerate(self.pushes):
            assert all(n % (RUN * cards) == 0 for n in x.lengths)
            share, error = x.entries // cards, (x.D + x.classes) / ORDER
            n, t, bits = folded_code(TAIL + 2 * cards * share, F.chain, engine.settings.byte_price * (not p.toy))
            table = SimpleNamespace(trees=Trees(p, g, share, n, t), bits=bits, error=error)
            table.work = (
                3
                if p.toy
                else max(128.1 + math.log2(error), F.chain.round_bits + math.log2(g * math.sqrt(error) * roots))
            )
            tables.append(table)
        self.undo = G.power("m j", G.power("k", self.bases, p.const(ORDER - 1)), self.limbs)

        factor = None
        for m in range(g):
            for i, (x, table) in enumerate(zip(self.pushes, tables)):
                with F.tag("push"):
                    part = G.field("h", True, run=x.entries // RUN // cards, card=cards, word=RUN)
                    self.push(m, i, factor, part)
                with F.tag("hash"):
                    G.spread(table.trees.tables.at(tree=m), G.copy("card run word", part))
                    table.trees.commit()
                    engine.count_round(0, (32 + 16 * POINTS - 8) / 16)
                    engine.risk("outside points and folds", 2.0**-220)
                with F.tag("work"):  # two neighbouring amounts, which are as good as table.work on average
                    engine.work(int(table.work) + (m + 1 > g * (2 ** (1 - table.work % 1) - 1)))
                    engine.risk("rounds of the chain", table.error)
                    own = [a.at(m=m, push=i).slice("which", 0, 1 + (x.classes > 1)) for a in (z, self.t)]
                    G.power(own[0], self.twos.rename(k="h"), exponents(p, own[1]), self.two_logs)
                    p.note("round", self, m=m, i=i)
                with F.tag("factors"):  # These lines are dropped if the call doesn't read them.
                    by_word, by_run, undo = self.factors(i, m, 1)
                    factor, first = G.sum("m run word", by_run, by_word), undo.axes["run"]
                    G.sum(factor.slice("run", 0, first), by_run.slice("run", 0, first), by_word, undo)
        p.note("rounds", self)
        return tables

    def factors(self, i, first, count, deal=lambda a: a):
        """Those of some rounds of push i: two short arrays, and a third for the first runs of class 0."""
        p, G, x, z = self.p, self.G, self.pushes[i], self.z.slice("m", first, count)
        by_word = G.power("m word", z.at(push=i, which=0), p.const(range(RUN), word=RUN))
        by_run = G.power(
            "m run",
            z.at(push=i, which=0),
            deal(p.const([x.lift + e for n in x.lengths for e in range(0, n, RUN)], run=x.entries // RUN)),
        )
        if x.classes > 1:
            classes = p.const(np.repeat(range(x.classes), np.array(x.lengths) // RUN), "list", run=x.entries // RUN)
            by_run = G.sum(
                "m run",
                by_run,
                G.power("m c", z.at(push=i, which=1), p.const(range(x.classes), c=x.classes)).take("c", deal(classes)),
            )
        if i:
            values, numbers = np.unique(x.phi, return_inverse=True)
            powers = G.power("m number", z.at(push=i - x.back, which=0), p.const(values, number=len(values)))
            return (
                by_word,
                by_run,
                powers.take("number", deal(p.const(numbers, "list", run=len(numbers) // RUN, word=RUN))),
            )
        lows = [lo for hi, lo in self.curves for _ in hi]
        w, used = len(lows[0]), len(lows) * len(lows[0])
        shape = dict(run=round_up(used, RUN * p.cards) // RUN, word=RUN)
        pieces = p.const([min(e // w, len(lows) - 1) for e in range(shape["run"] * RUN)], "list", **shape)
        lows = p.const([lows[e // w][e % w] if e < used else 0 for e in range(shape["run"] * RUN)], **shape)
        return (
            by_word,
            by_run,
            G.power("m run word", self.undo.slice("m", first, count).take("j", deal(pieces)), deal(lows)),
        )

    def open_tables(self, tables):
        """Returns the terms on the tables' pairs, and their root."""
        p, G, engine, cards, terms = self.p, self.G, self.F.engine, self.p.cards, []
        root = engine.waiting_root([], [piece for table in tables for piece in table.trees.pieces()])
        engine.work(self.F.chain.leaf_work)
        for i, table in enumerate(tables):
            table.trees.open()
            p.note("fold_open", table.trees, i=i)
            t, n = table.trees.t, table.trees.n
            engine.risk("positions", 2.0 ** (-table.bits * t) + 2.0**-190)
            engine.bytes["folded trees"] += self.g * t * (128 + 32 * round(math.log2(n / t) + 1))
        engine.work()
        for table in tables:
            engine.risk("outside points and folds", 2.0**-126)
            table.trees.weigh(root, engine.binary_phi)
        p.note("fold_weigh", self, root=root)
        for i, (x, table) in enumerate(zip(self.pushes, tables)):
            by_word, by_run, undo = self.factors(
                i, 0, self.g, lambda a: a.split("run", run=a.axes["run"] // cards, card=cards).by_card("card")
            )
            runs, first = x.entries // RUN // cards, undo.axes["run"]
            h = table.trees.tables.reshape(m=self.g, run=runs, word=RUN)
            factor = G.sum("m run word", by_run.slice("run", 0, first), by_word, undo)
            at = Summand([], [h]).at
            summands = [Summand([factor], [h.slice("run", 0, first)], at), Summand([], [h], at)]
            if first < runs:
                summands.append(
                    Summand(
                        [by_word, by_run.slice("run", first, runs - first)], [h.slice("run", first, runs - first)], at
                    )
                )
            p.note("table_sums", self, i=i, summands=summands)
            self.E.sumcheck(summands)
            on_run = G.zero(G.field("weights", run=runs))
            for s, start in zip(summands, (0, 0, first)):
                G.sum(on_run.slice("run", start, s.sizes["run"]), s.coefs[0], s.eq("run"), add=True)
            right, low = G.sum("run word", on_run, s.eq("word")), min(32, self.g)
            left = G.zero(G.field("weights", i=32))
            G.copy(left.slice("i", 0, low), s.point.eq(at["m"], i=low))
            on_group = G.sum("group", s.eq_card, s.point.eq(at["m"] + log2(low), group=self.g // low))
            for group, (piece, *_) in enumerate(table.trees.laid[2::3]):
                terms.append(
                    (root, piece.buffer, 0, {"left": left, "right": right, "pages": on_group.slice("group", group, 1)})
                )
        return terms, [root]

    # Steps 6 and 7

    def hash_ends(self):
        def hash_waiting():
            self.Y_roots |= dict.fromkeys(waiting, engine.waiting_root([], list(waiting)))
            for y in waiting.values() if F.chain.lends else ():
                p.drop(y)
            waiting.clear()

        F, p, G, engine, waiting = self.F, self.p, self.G, self.F.engine, {}
        self.e, Y, self.Y_roots = [self.cells(lot, "e", 2, self.e_most) for lot in self.lots], [], {}
        for lot, e in zip(self.lots, self.e):
            self.make(self.write_e, lot, self.t, e)
            Y.append({})
            for part in lot.parts:
                y = lot.elements("Y", part, page=lot.pages, place=F.chain.page)
                if waiting and sum(b.n for b in waiting) + y.size > 32 * F.chain.root_columns:
                    hash_waiting()
                Y[-1][part] = G.power(y, self.twos, e.slice("unit", *part), self.two_logs)
                waiting[y.buffer] = y
                if F.chain.lends:
                    with p.recipe():
                        G.power(y, self.twos, e.slice("unit", *part), self.two_logs)
            self.used(e)
        hash_waiting()
        p.note("ends", self, Y=Y)
        self.Y = Y
        S = Sums(F, Net(F, F.chain.page), self.e, 120, self.in_turn)
        F.freeze_hashed([S.table])
        root = engine.waiting_root([S.table.handle], [])
        on_card, on_unit, on_half, on_page = (
            engine.coins(each=True),
            engine.coins(unit=self.units),
            engine.coins(k=2),
            engine.coins(page=self.pages),
        )
        coins, on_unit = [on_card, on_unit, on_half, on_page], p.sum("unit", on_card, on_unit)
        on_place = S.join([[on_unit, on_half, on_page.slice("page", lot.first, lot.pages)] for lot in self.lots], coins)
        with F.tag("link"):
            p.note("term_on_e", self, on_unit=on_unit, on_half=on_half, on_page=on_page, on_place=on_place)
            self.link(on_unit, on_half, on_page, on_place)
        return S, Y, root

    def fold_e(self, on_unit, on_half):
        """The total over cards, units and halves, on (page, place)."""
        p, out = self.p, self.p.field("fold", page=self.pages, place=self.F.chain.page)
        for e, lot in zip(self.in_turn(self.e), self.lots):
            p.sum(out.slice("page", lot.first, lot.pages), p.sum("unit k", on_unit, on_half), e)
            if self.F.chain.lends:
                p.bring(*self.Y[lot.number].values())
        return out

    def to_squares(self, on_unit, on_half, on_page, on_place, more=None):
        """Two sum-checks bring the term on e to a point on (band, block), and one on the place in a block. Returns the last summand, and eq at that place.
        more(values, on_key) adds e on squares that no tile has."""
        F, p, g, bands = self.F, self.p, self.g, self.tokens // self.g
        folds = self.fold_e(on_unit, on_half)
        F.engine.sumcheck(
            [
                s := p.note(
                    "e_by_places",
                    Summand(
                        [on_place.split("place", tile=self.per_page, key=g)],
                        [p.sum("place", on_page, folds).split("place", tile=self.per_page, key=g)],
                    ),
                    run=self,
                )
            ]
        )
        there, on_key = np.flatnonzero(self.exists), s.eq("key")
        tiles, squares = p.const(there, "list", there=len(there)), p.const(
            (self.band_of * bands + self.block_of)[there], "list", there=len(there)
        )
        weights, values = (p.zero(p.field(name, square=bands * bands)) for name in ("weights", "e"))
        p.sum(
            weights.take("square", squares),
            p.sum("page tile", s.coefs[0], on_page, s.eq("tile")).reshape(tile=len(self.exists)).take("tile", tiles),
            add=True,
        )
        p.sum(
            values.take("square", squares),
            p.sum("tile", folds.reshape(tile=len(self.exists), key=g), on_key).take("tile", tiles),
            add=True,
        )
        if more:
            more(values, on_key)
        F.engine.sumcheck([s := p.note("e_by_squares", Summand([weights], [values]), run=self)])
        p.note("e_by_layers", self)
        return s, on_key

    def merge_places(self, Y, betas):
        G, summands = self.G, []
        for y, weights in zip(Y, betas):
            for part, on_page, on_place in weights:
                summands.append(
                    Summand([on_place], [G.sum("place", G.sum("unit page", *on_page), y[part], each=False)])
                )
        self.p.note("places_sum", self, summands=summands)
        self.E.sumcheck(summands)
        left, right, terms, left_over = (
            summands[0].point.eq(0, i=32),
            summands[0].point.eq(5, i=self.F.chain.page // 32),
            [],
            iter(summands),
        )
        for y, weights in zip(Y, betas):
            pages = {
                part: G.zero(G.field("weights", True, unit=a.axes["unit"], page=a.axes["page"]))
                for part, a in y.items()
            }
            for part, on_page, _ in weights:
                G.sum(pages[part], next(left_over).coefs[0], *on_page, add=True)
            terms += [
                (self.Y_roots[a.buffer], a.buffer, 0, {"left": left, "right": right, "pages": pages[part]})
                for part, a in y.items()
            ]
        return terms

    def merge_bits(self, claims, roots):
        G, terms = self.G, []
        self.p.note(
            "bits_sum",
            self,
            summands=(summands := [Summand([x.weights], [x.fold], {"bit": 0, "k": 7}) for x in claims]),
        )
        self.E.sumcheck(summands)
        for x, s in zip(claims, summands):
            pages = G.sum("unit k page", s.coefs[0], s.eq("k"), *x.on_page)
            terms.append(
                (
                    roots[x.sums],
                    x.sums.table.planes.buffer,
                    x.sums.firsts[x.lot] * x.right.size,
                    {"left": x.left, "right": x.right, "pages": pages},
                )
            )
        return s.eq("bit"), terms
