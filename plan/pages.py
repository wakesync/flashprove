# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables with rooms lie in pages (spec/HIDING.md, section 6).

The engine's physical steps see only regions, which are tables of public sizes. A table with rooms is a piece of a region.
"""

from functools import cache, partial
from itertools import accumulate
from math import gcd, prod
from types import SimpleNamespace

from plan.draws import product, recut
from plan.engine import Table, diagonal
from plan.equation import Point, Summand
from plan.program import PRIME, Array, log2, row_major, sizes_of
from plan.rooms import Mask, Size, alive, fixed, is_roomy, masks_of, parts_of, piece_of, switches
from plan.short import with_rounds
from plan.words import digest

ROWS = 256


def is_paged(t):
    return any(map(is_roomy, t.shape))


def chunk_axes(shape):
    """One axis for each part of j1 and j2."""
    return {f"c{i}": piece_of(part) for i, part in enumerate((*parts_of(shape[0]), *parts_of(shape[2])))}


class Labels:
    """Each piece has a subcube of addresses, one for each chunk, and so have the blank pages. A page's label is its address.
    Pages come in bundles, whose addresses differ only in the lowest bits. The words are a bundle's other bits, each as a one-hot.
    """

    def __init__(self, p, pieces, pages, bundle=1):
        self.p, self.pages, self.count, self.bundle, self.low = p, pages, len(pieces), bundle, log2(bundle)
        assert pages % bundle == 0 and all(
            bundle == 1 or type(n := [*t.chunks.values()][-1]) is int and n % bundle == 0 for t in pieces
        )
        self.steps = [
            dict(zip(reversed(t.chunks), accumulate((log2(n) for n in reversed(t.chunks.values())), initial=0)))
            for t in pieces
        ]
        widths, self.bases, end = [*(sum(map(log2, t.chunks.values())) for t in pieces), self.low], {}, 0
        for i in sorted(range(self.count + 1), key=lambda i: -widths[i]):
            self.bases[i], end = end, end + 2 ** widths[i]
        self.bits, self.firsts, rows, kinds = log2(end), [], [], []
        for i, (t, steps) in enumerate(zip(pieces, self.steps)):
            self.firsts.append(Size(i, len(rows)))
            addresses = [self.bases[i]] * bool(alive(t.shape[1]))
            for axis, n in t.chunks.items():
                addresses = [x + (k << steps[axis]) for x in addresses for k in range(alive(n))]
            rows += addresses
            kinds += [i] * len(addresses)
        assert len(rows) <= pages, f"{len(rows)} chunks don't fit {pages} pages"
        forms = lambda n: sorted(mask.form() for mask in masks_of(n))
        switches = lambda n: sorted((mask.unit or mask).form() for mask in masks_of(n))  # whatever the slots
        axes = [
            [
                [int(n) >> max(self.low - steps[a], 0), max(steps[a] - self.low, 0), forms(n)]
                for a, n in t.chunks.items()
            ]
            for t, steps in zip(pieces, self.steps)
        ]
        self.form = [
            [self.bases[i] >> self.low, *x]
            for i, x in enumerate([*zip(axes, (switches(t.shape[1]) for t in pieces)), ([], [])])
        ]
        self.masks = sorted(
            {mask.unit or mask for t in pieces for n in t.shape for mask in masks_of(n)}, key=lambda mask: mask.name
        )
        self.used, self.at, blank = Size(pages, len(rows)), {}, range(len(rows), pages)
        self.address, self.kind = map(
            self.listed,
            ([*rows, *(self.bases[self.count] + i % bundle for i in blank)], kinds + [self.count] * len(blank)),
        )
        self.rows = [x >> self.low for x in rows[::bundle]] + [self.bases[self.count] >> self.low] * (
            (pages - len(rows)) // bundle
        )

    def listed(self, data):
        """For the model's program."""
        out = self.p.new("list", "pages", page=self.pages)
        self.p.emit("const", {"out": out.buffer.name, "data": data}, (), [out])
        return out

    def load(self):
        """Only the class's program reads them."""
        if not hasattr(self, "bit"):
            n = self.bits - self.low
            self.bit = self.p.words(
                name := "pages" + digest([len(self.rows), n, self.form])[:16],
                [x >> b & 1 == side for x in self.rows for b in range(n) for side in (0, 1)],
                1,
                (0, 1),
                bundle=len(self.rows),
                bit=n,
                side=2,
            ).at(side=1)
            *own, known = *self.p.told.at[name][:3], [n, *self.form]
            assert digest([*self.p.told.at[name][3:], known][0]) == digest(known), "two forms have one name"
            self.p.told.at[name] = *own, known
        return self.bit

    def at_address(self, i, t, array):
        """The part of an array on addresses that piece i has."""
        return array.substitute(
            "address", self.bases[i], **{axis: (n, 2 ** self.steps[i][axis]) for axis, n in t.chunks.items()}
        )

    def at_blank(self, array):
        return array.substitute("address", self.bases[self.count], sub=(self.bundle, 1))

    def by_page(self, array, axis="address", used=True):
        """The array at each page's address or kind. Only the model's program can read it."""
        return array.take(axis, getattr(self, axis).slice("page", 0, self.used if used else self.pages))

    def eq(self, r):
        """For each bundle, eq of its bits and the point r, which has the lowest bits too."""
        p, bit, key = self.p, self.load(), (r.buffer, r.offset)
        if key not in self.at:
            r = r.slice("round", self.low, self.bits - self.low).rename(round="bit")
            unset, rise = (
                p.sum(p.sum("bit", r, scale=scale), scale=more, add=True) for scale, more in ((-1, 1), (2, -1))
            )  # 1 - r and 2 r - 1
            factor = p.sum(p.sum("bundle bit", bit, rise), unset, add=True)
            factors = [factor.at(bit=b) for b in range(r.size)]
            while factors[1:]:
                factors = [p.sum("bundle", *factors[:2]), *factors[2:]]
            self.at[key] = factors[0]
        return self.at[key]

    def value(self, r, on_page):
        """The sum over the pages of on_page x eq(r, the address)."""
        p, within = self.p, self.p.eq(r.slice("round", 0, self.low), sub=self.bundle)
        return p.sum(
            "", self.eq(r), p.sum("bundle", on_page.split("page", bundle=len(self.rows), sub=self.bundle), within)
        )


class Blank:
    R = ROWS


class Region(Table):
    def __init__(self, program, name, pieces, pages, along, labels, real=True):
        """A real one has its own planes. In the model's program these end before the blank pages."""
        planes, self.held = program.new("planes", name, True, place=fixed(pages * along), row=ROWS), pages
        if real and program.short is not None:
            self.held = max(1, alive(labels.used))
            program.short[planes.buffer] = self.held * along * ROWS
        super().__init__(
            program, name, (pages, along, 1), ROWS, 1, planes=planes.but(axes={"place": pages * along, "row": ROWS})
        )
        self.members, self.real, self.keeps_chunks = pieces, real, not real
        self.labels, self.blank = labels, Blank()
        for t, first in zip(pieces, self.labels.firsts):
            t.region, t.page = self, first

    def pages_of(self, t, array):
        """A piece's part of an array on pages, whose buffer has a fixed size. Only the model's program can read it."""
        part = array.substitute(
            "page",
            t.page,
            **{axis: (n, step) for (axis, n), step in zip(t.chunks.items(), map(row_major(t.chunks).get, t.chunks))},
        )
        return part.repeat(alive=Size(2, int(bool(alive(t.shape[1]))))) if is_roomy(t.shape[1]) else part

    def laid(self, t, inside=False):
        """A piece's planes, shape and rows, as the prover's instructions read them, or as they lie in the region's planes."""

        def unless_dead(n):
            return Size(int(n), alive(n) * bool(alive(along)), parts=parts_of(n)) if is_roomy(along) else n

        along = t.shape[1]
        if not (inside or t.planes.buffer is self.planes.buffer):
            return t.planes, (unless_dead(t.shape[0]), along, t.shape[2]), t.R
        chunks = unless_dead(prod(t.chunks.values()))
        return (
            Array(self.planes.buffer, {"place": chunks * along, "row": ROWS}, offset=t.page * self.shape[1] * ROWS),
            (chunks, along, 1),
            ROWS,
        )


class Pages:
    """A mixin for an engine."""

    def __init__(self, program, **settings):
        super().__init__(program, **settings)
        s = self.settings
        assert self.cards > 1 and min(s.widest_rider, s.widest_sums) >= ROWS
        self.labelled, self.switches, program.short = {}, {}, {}
        self.addressed = []  # see close_addressed

    is_paged = staticmethod(is_paged)
    fewer_pages = {}  # by A, for the next tick's prescribed tables

    def table_made(self, t):
        if is_paged(t):
            assert t.R <= ROWS and not t.coded, f"{t.name} doesn't fit a page"
            assert not masks_of(Size(0, 0, 0, parts_of(t.shape[1])[1:])) and alive(t.shape[1]) in (0, int(t.shape[1]))
            assert all((m.unit or m).room == 1 for m in masks_of(t.shape[1])), f"only a switch can lie along {t.name}"
            t.chunks = chunk_axes(t.shape)
            if any(n == 1 and switches([n]) - switches(t.shape[1:2]) for n in t.chunks.values()):
                raise ValueError(f"{t.name} has a mask on a single chunk")

    def in_regions(self, tables, hashed):
        """The physical tables."""
        found, by_along = {}, {}
        for t in tables:
            if hasattr(t, "region"):
                found[t.region] = None
            elif is_paged(t):
                by_along.setdefault(int(t.shape[1]), []).append(t)
            else:
                found[t] = None
        for along, pieces in by_along.items():
            _, *pages, bundle = (*next(x for x in self.settings.pages if x[0] == along), 1)[:4]
            pages[0] = self.fewer_pages.get(along, pages[0])
            labels = Labels(self.p, pieces, pages[hashed], bundle)
            found[region := Region(self.p, f"pages of {along}", pieces, pages[hashed], along, labels, real=hashed)] = (
                None
            )
            if hashed:
                self.lay(region)
                with self.p.recipe(2, further=len(pieces)):
                    self.lay(region)
        return list(found)

    def lay(self, region):
        p = self.p
        p.emit("zero", {"out": region.planes.buffer.name}, [t.planes for t in region.members], [region.planes])
        for t in region.members:
            J1, A, J2 = t.shape
            out = region.laid(t, True)[0].reshape(j1=J1, j2=J2, a=A, row=ROWS).slice("row", 0, t.R)
            p.copy(out, Array(t.planes.buffer, dict(j1=J1, a=A, j2=J2, row=t.R)))

    def hash(self, tables, riders=False):
        assert not any(t.claims or hasattr(t, "region") for t in tables if is_paged(t)), "a table is hashed too late"
        super().hash(self.in_regions(tables, True), riders)

    def begin_tick(self, tables, last=False, hash=()):
        physical = self.in_regions(tables, False)
        for region in (t for t in physical if isinstance(t, Region)):
            assert set(region.members) <= set(tables), f"the tables of {region.name} must tick together"
        return self.members_of(super().begin_tick(physical, last, hash))

    def members_of(self, copies):
        return [x for copy in copies for x in getattr(copy, "members", [copy])]

    def end_tick(self, *steps):
        pieces = [t for region in self.regions(self.tick) for t in region.members]
        for t in pieces:
            t.state = "closed"
        self.waiting -= set(pieces)
        return self.members_of(super().end_tick(*steps))

    def regions(self, tick):
        return [t for t in tick.tables if isinstance(t, Region)]

    # Steps 1, 4 and 5

    def kinds(self, tick):
        return [x for t in tick.tables for x in ([*t.members, t.blank] if isinstance(t, Region) else [t])]

    def listed(self, tick):
        """What the prover's instructions list in place of the regions."""
        p, found = self.p, []
        for t in tick.tables:
            if not isinstance(t, Region):
                t.G = tick.grams.add(row=t.R, col=t.R)
                found.append(t)
                continue
            t.blank.G = tick.grams.add(row=ROWS, col=ROWS)
            for x in t.members:
                planes, shape, R = t.laid(x)
                x.G, first = tick.grams.add(row=R, col=R), t.first + x.page * t.blocks * self.settings.block
                found.append(SimpleNamespace(piece=x, planes=planes, shape=shape, R=R, G=x.G, first=first))
        return found

    def numbered_line(self, tick):
        super().numbered_line(tick)
        for t in self.regions(tick) if self.p.lines[-1].op == "sums" else ():  # for the audit
            t.told = dict(
                name=t.planes.buffer.name, first=t.first, pages=t.shape[0], A=t.shape[1], blank=t.blank.G.offset
            )
            self.p.lines[-1].fields.setdefault("regions", []).append(t.told)

    def read_table(self, tick, t):
        if not isinstance(t, Region):
            return super().read_table(tick, t)
        p, pages = self.p, t.shape[0]
        t.z = tick.readings.add(claim=1 + len(t.claims) + t.late_claims, **t.chunks, row=ROWS)
        t.told |= dict(z=[t.z.buffer.name, t.z.offset, t.z.size], common=len(t.claims))
        common, t.own = (
            p.zero(p.field("row values", True, claim=max(1, n), page=fixed(pages), row=ROWS))
            for n in (len(t.claims), max(len(x.claims) for x in t.members))
        )
        t.L = None
        for x in t.members:
            planes, shape, R = t.laid(x)
            claims = [*t.claims.values(), *x.claims.values()]
            z = p.field("row values", True, claim=max(1, len(claims)), **x.chunks, row=R)
            laid = SimpleNamespace(planes=planes, shape=shape, R=R)
            laid.among = lambda array: Array(
                movable(array).buffer,
                array.axes | {"chunk": shape[0] * shape[2]},
                offset=t.among(array).offset + x.page * array.strides["chunk"],
            )
            self.read_subsets(tick, laid, [(c.wa, c.wl, z.at(claim=i)) for i, c in enumerate(claims)])
            others = {axis: ROWS if axis == "row" else n for axis, n in laid.L.axes.items() if axis != "chunk"}
            t.L = t.L or p.zero(p.ints("L", laid.L.buffer.digits, page=fixed(pages), **others))
            p.copy(
                t.pages_of(x, t.L).slice("row", 0, laid.L.axes["row"]),
                laid.L.reshape(**x.chunks, **others | {"row": laid.L.axes["row"]}),
            )
            for out, first, count in (common, 0, len(t.claims)), (t.own, len(t.claims), len(x.claims)):
                if count:
                    p.copy(
                        t.pages_of(x, out).slice("claim", 0, count).slice("row", 0, R), z.slice("claim", first, count)
                    )
        if t.claims:
            p.copy(t.z.slice("claim", 1, len(t.claims)).at(j2=0).rename(j1="page"), common)
        t.L = t.L.reshape(chunk=pages, **others)

    def multiply_bits(self, f):
        super().multiply_bits(f)
        line = self.p.lines[-1]
        for t, listed, L in zip(f.tables, line.fields["tables"], f.L):
            if isinstance(t, Region):
                listed["J1"] = Size(t.shape[0], t.held)
                with self.p.beside(line):
                    self.p.zero(L)

    def entry_rules(self, t):
        if not isinstance(t, Region):
            return super().entry_rules(t)
        self.term(diagonal(t.blank.G), coins := self.coins(row=ROWS))
        t.unused = self.coins(kind=len(t.members)), self.coins(row=ROWS)
        self.p.note("blank_pages", t, coins=coins, on_kind=t.unused[0], on_row=t.unused[1])
        for x in t.members:
            super().entry_rules(x)
        self.labelled.setdefault(t.labels, t.members)

    def count_places(self, t):
        sizes = t.chunks | {"a": t.shape[1]}
        if not is_paged(t):
            return super().count_places(t)
        parts = [piece_of(part) for n in sizes.values() for part in parts_of(n)]
        ones = [self.p.const([1] * int(n), i=n) for n in parts if is_roomy(n)]
        return [self.p.sum("", a) for a in ones], prod(n for n in parts if not is_roomy(n))

    def tie_labels(self, labels, members, r):
        """Labels are one to one on the live chunks. (The one-time proof shows that they are bits.) Until this holds, a table has
        no one reference. So it joins only after the last tick. r comes from a sum-check, whose rounds count its error.
        """
        p, coin = self.p, self.coins()
        with p.only("class"):
            on_address = p.eq(r, address=2**labels.bits)
            self.constant(coin, labels.value(r, p.const([1] * labels.pages, page=labels.pages)))
            blank = p.sum("", labels.at_blank(on_address), scale=pow(labels.bundle, -1, PRIME))
            self.constant(coin, blank, scale=-labels.pages)
            for i, x in enumerate(members):
                own = labels.at_address(i, x, on_address)
                self.constant(
                    coin,
                    p.sum(
                        p.sum("", own),
                        own.but(buffer=blank.buffer, strides=dict.fromkeys(own.axes, 0), offset=0),
                        scale=-1,
                        add=True,
                    ),
                    *self.switch(x),
                    scale=-1,
                )

    def lay_gram(self, G, W, t, total):
        """Rows past those that a piece lays must be 0."""
        p, rows = self.p, t.G.axes["row"]
        if not self.regions(self.tick):
            return super().lay_gram(G, W, t, total)
        own = [a.slice("row", 0, rows).slice("col", 0, rows) for a in (G, W)]
        if hasattr(t, "shape"):  # A blank page's is 0, and so is that of a piece without places.
            with p.only("model"):
                p.sum(own[0], t.G.repeat(alive=Size(2, int(bool(alive(prod(t.shape)))))), add=True)
        p.copy(own[1], self.weight(t.G))
        if hasattr(t, "region") and (R := t.G.axes["row"]) < ROWS:
            on_kind, on_row = t.region.unused
            self.p.sum(
                diagonal(W).slice("row", R, ROWS - R),
                on_kind.at(kind=t.region.members.index(t)),
                on_row.slice("row", R, ROWS - R),
                add=True,
            )

    def own_claims(self, tick):
        """For each region the product of its pieces' row values and their weights, which depend on the labels."""
        p, rounds = self.p, log2(tick.rows)
        for t in self.regions(tick):
            theta = p.zero(p.field("weights", True, **t.own.axes | {"page": fixed(t.shape[0])}))
            with p.only("model"):
                for x in t.members:
                    for i, c in enumerate(x.claims.values()):
                        p.copy(t.pages_of(x, theta.at(claim=i)).slice("row", 0, x.R), c.theta)
            plain = dict(t.own.axes, page=t.shape[0])
            t.product = Summand(
                [], [with_rounds(p, a.but(axes=plain), rounds) for a in (theta, t.own)], {"row": 0, "page": rounds}
            )
        return [t.product for t in self.regions(tick)]

    def add_own(self, tick, linear, on_z):
        p = self.p
        for t, s in ((t, s) for t, s in zip(tick.tables, on_z) if isinstance(t, Region)):
            assert s.at["j1"] == t.product.at["page"] or t.shape[0] == 1
            t.omega, t.on_claim = p.copy("j1 j2", s.eq("j1").repeat(j2=1)), p.sum("claim", s.coefs[0], s.eq("claim"))
            t.on_own = p.sum("claim", t.product.coefs[1], t.product.eq("claim"))
            t.on_page = p.copy(p.field("weights", page=fixed(t.shape[0])), s.eq("j1").rename(j1="page"))
            p.sum(linear.slice("row", 0, ROWS), t.on_page, t.on_own, t.own, add=True)

    def to_addresses(self, tick, t, on_cards, k, own, s):
        """All weights that depend on the labels are at points by now. Their terms become one on M, which has for each address
        its page's weights: part 0 in the sum-check on the row values, parts 1 and 2 on u, with and without those of part 0.
        """
        p, labels, at, product, blocks = self.p, t.labels, self.at_u(tick, s), t.product, t.blocks
        run = gcd(blocks, first := t.first // self.settings.block, at.middle.size)
        lower = s.point.eq(start := s.at["col"] + log2(self.u_run), lower=run)
        coarse = p.sum("side grain i", at.top, s.point.eq(start + log2(run), i=at.middle.size // run))
        coarse = coarse.reshape(side=tick.sides, i=coarse.size // tick.sides).substitute(
            "i", first // run, page=(t.shape[0], blocks // run), upper=(blocks // run, 1)
        )
        on_page = p.zero(p.field("weights", part=3, upper=blocks // run, page=fixed(t.shape[0])))
        p.copy(on_page.at(part=0, upper=0), t.on_page)
        p.sum(on_page.at(part=1), coarse, on_cards, t.on_page)
        p.sum(on_page.at(part=2), coarse)

        on_slot, on_row, on_card = (
            p.sum("claim", product.coefs[0], product.eq("claim")),
            product.eq("row"),
            product.point.eq(product.r.size - log2(self.cards), card=self.cards),
        )
        by_address = p.zero(p.field("weights", address=2**labels.bits))
        with p.only("model"):
            theta = p.sum("page", p.sum("page row", product.secret[0], on_slot), on_row, product.eq_card, each=False)
            p.copy(labels.by_page(by_address), theta)
        for i, x in enumerate(t.members):
            for n, c in enumerate(x.claims.values()):
                for on_chunks in c.on_chunks:
                    weights = on_chunks(on_card, on_row)
                    with p.only("class"):
                        p.sum(
                            labels.at_address(i, x, by_address), on_slot.at(claim=n), weights, *self.switch(x), add=True
                        )
        own = p.sum(
            "kind upper", own.split("a", upper=blocks // run, lower=run, i=at.low.size), lower, at.low, s.coefs[1]
        )
        k = p.sum(p.sum("kind", k.at(power=1), s.coefs[1]), k.at(power=0), s.squares.coefs[1], add=True)

        def weigh(weights):
            p.copy(weights.at(part=0, upper=0), by_address)
            with p.only("class"):
                for i, x in enumerate(t.members):
                    mine = labels.at_address(i, x, weights)
                    p.sum(mine.at(part=1), own.at(kind=i))
                    p.sum(mine.at(part=2), k.at(kind=i), *self.switch(x))
            with p.only("model"):
                for part, by_kind in (1, own), (2, k):
                    p.copy(labels.by_page(weights.at(part=part)), labels.by_page(by_kind, "kind"))
            p.sum(labels.at_blank(weights.at(part=2)), k.at(kind=labels.count))

        self.addressed.append((t, on_page, weigh, t))

    def close_addressed(self):
        """Each entry is weights x M, where M has at each address the sum of on_page over the pages with this label.
        One sum-check at the end serves all, so that each label meets one point."""
        p, waiting, self.addressed, summands = self.p, self.addressed, [], []
        for t, on_page, weigh, _ in waiting:
            labels, others = t.labels, {axis: n for axis, n in on_page.axes.items() if axis != "page"}
            weights, M = (
                p.zero(p.field(name, **others, address=2**labels.bits)) for name in ("weights", "pages by address")
            )
            weigh(weights)
            with p.only("model"):
                p.sum(labels.by_page(M, used=False), on_page, add=True)
            summands.append(Summand([weights], [M]))
        if not summands:
            return
        self.sumcheck(p.note("addressed", summands, keys=[(t, key) for t, *_, key in waiting]))
        for (t, on_page, *_), s in zip(waiting, summands):
            [M], r = s.secret, s.r.slice("round", 0, t.labels.bits)
            others = [s.eq(axis) for axis in M.axes if axis != "address"]
            with p.only("model"):
                self.constant(s.coefs[0], p.sum("address", M, *others), s.eq("address"))
            with p.only("class"):
                self.constant(s.coefs[0], t.labels.value(r, p.sum("page", on_page, *others)))
        for labels, members in self.labelled.items():
            self.tie_labels(labels, members, s.r.slice("round", 0, labels.bits))

    def switch(self, t):
        """Factors that are 1 if the table is live, and else 0."""
        if not is_roomy(along := t.shape[1]):
            return []
        if (masks := masks_of(along)) not in self.switches:
            slots, side, self.p.side = piece_of(parts_of(along)[0]), self.p.side, None
            self.switches[masks] = self.p.sum(
                "", self.p.const([1] * int(slots), slot=slots), scale=pow(int(slots), -1, PRIME)
            )
            self.p.side = side
        return [self.switches[masks]]

    def close_waiting(self):
        super().close_waiting()
        self.close_addressed()

    def open_all(self):
        super().open_all()
        assert not self.addressed

    def draws_by_address(self, uses, hidden, r):
        """The terms on weights that hold both labels and draws, at the point on the bytes that the summands in 'hidden' have left."""
        p, point, by_region = self.p, Point(self.p, r), {}
        for use in uses:
            by_region.setdefault((use.toss, use.paged.piece.region), []).append(use)
        for (toss, t), own in by_region.items():
            labels, (again, groups, sides), pitch = t.labels, toss.axes.values(), t.blocks * toss.in_block["group"]
            assert t.shape[1] % toss.g == 0, f"the pages of {t.name} must hold whole groups"
            run = gcd(
                pitch, t.shape[1] // toss.g, t.first // toss.g, groups, 2**40
            )  # groups that share all but their last bits
            lower, bits = point.eq(0, lower=run, side=sides), log2(run * sides)
            upper = point.eq(bits, i=toss.n // (run * sides)).split("i", again=again, i=groups // run)
            upper = upper.substitute(
                "i", t.first // toss.g // run, page=(t.shape[0], pitch // run), upper=(pitch // run, 1)
            )
            upper = p.copy(p.field("weights", again=again, upper=pitch // run, page=fixed(t.shape[0])), upper)
            self.addressed.append(
                (t, upper, partial(self.weigh_draws, t, own, run, [hidden[toss].coefs[1], lower]), (toss, t))
            )

    def weigh_draws(self, t, uses, run, more, weights):
        p = self.p
        for use in uses:
            x, count = use.paged.piece, int(prod(use.paged.groups.values()))
            # The switch goes with the cards' factors. If these went into the table, the weights lack it.
            factors = [*more, *use.paged.lost, *recut(p, use.weights, use.paged.groups, {"upper": count // run, "lower": run})]
            out = spelled(t.labels.at_address(t.members.index(x), x, weights), x.chunks, use.paged.chunk).slice(
                "upper", 0, count // run
            )
            while factors[6:]:
                factors = [product(p, sizes_of(factors[:2]), factors[:2]), *factors[2:]]
            p.sum(out, *factors, add=True)

    # Step 6

    def for_lanes(self, tick, t):
        if not hasattr(t, "piece"):
            return super().for_lanes(tick, t)
        p, x = self.p, t.piece
        region, claims = x.region, [*x.region.claims.values(), *x.claims.values()]
        if x is region.members[0]:
            region.mix, common = p.field("mix", claim=region.on_claim.size + region.on_own.size), region.on_claim.size
            p.copy(region.mix.slice("claim", 0, common), region.on_claim)
            p.copy(region.mix.slice("claim", common, region.on_own.size), region.on_own)
        omega = Array(region.on_page.buffer, x.chunks, offset=x.page)
        return (
            t.planes,
            t.shape,
            x.k,
            omega,
            tick.on_subsets,
            region.mix.slice("claim", 0, 1 + len(claims)),
            [(c.wa, c.wl) for c in claims],
        )

    def weigh_kind(self, tick, t, coef, on_cards):
        if not isinstance(t, Region):
            return super().weigh_kind(tick, t, coef, on_cards)
        p, labels = self.p, t.labels
        first, own = t.members[0].k, p.zero(p.field("weights", kind=labels.count, a=t.blocks * self.settings.block))
        k = p.field("k", kind=labels.count + 1, power=2)
        p.sum(
            k.slice("kind", 0, labels.count),
            coef,
            Array(first.buffer, dict(kind=labels.count, power=2), offset=first.offset),
        )
        p.sum(k.at(kind=labels.count), coef, t.blank.k.rename(i="power"))
        for i, x in enumerate(t.members):
            for n, c in enumerate(x.claims.values()):
                p.sum(
                    own.at(kind=i).slice("a", 0, t.shape[1]),
                    p.sum("", t.on_own.at(claim=n), c.wl, tick.eq_lane),
                    c.wa,
                    add=True,
                )
        linear = self.hidden(t.u, lambda s: self.to_addresses(tick, t, on_cards, k, own, s))
        linear, squares = (
            a.at(j2=0).rename(j1="page") for a in (linear, t.u.but(buffer=p.twins[self.weight(t.u, 2).buffer]))
        )
        with p.only("model"):
            by_page = p.copy(p.field("k", page=t.shape[0], power=2), k.at(kind=labels.count))
            p.copy(by_page.slice("page", 0, labels.used), labels.by_page(k, "kind"))
            p.sum(linear, on_cards, t.on_page, labels.by_page(self.on_blocks(own), "kind"), add=True)
            p.copy(squares, by_page.at(power=0))
            p.sum(linear, by_page.at(power=1), add=True)

    def hide(self, array):
        super().hide(array)
        self.hiding[array.buffer].squares = bool(self.tick and self.regions(self.tick))

    # Step 7

    def gather(self, copy):
        if not any(isinstance(d.table, Region) for d in copy.draws):
            return super().gather(copy)
        self.p.zero(copy.planes)
        for d in copy.draws:
            if isinstance(t := d.table, Region) and not t.whole:
                self.gather_pieces(copy, d)
                continue
            n = Size(d.places.size, d.places.size // d.table.shape[0] * getattr(d.table, "held", d.table.shape[0]))
            with self.p.only("model"):
                self.copy_rows(
                    copy,
                    copy.planes.slice("place", d.first, n),
                    d.table,
                    d.table.planes.take("place", d.places.slice("place", 0, n)),
                )

    def gather_pieces(self, copy, d):
        p, t, each = self.p, d.table, d.places.size // d.table.shape[0]
        drawn = movable(d.places).reshape(page=t.shape[0], a=each)
        out = movable(copy.planes).slice("place", d.first, d.places.size).reshape(page=t.shape[0], a=each, row=copy.R)
        with p.only("model"):
            n = Size(d.places.size, each * (alive(t.labels.used) == 0))  # The audit sees whose copy it is.
            self.copy_rows(
                copy, copy.planes.slice("place", d.first, n), t, t.planes.take("place", d.places.slice("place", 0, n))
            )
            for x in t.members:
                (J1, A, J2), numbers = x.shape, t.pages_of(x, drawn)
                places = p.new("list", "drawn", drawn.per_card, **x.chunks, a=switched(each, A))
                steps = {axis: step // J2 * A * J2 + step % J2 for axis, step in row_major(x.chunks).items()}
                p.index(places, steps=steps, terms=[(numbers, 1, t.shape[1], J2)])
                p.copy(t.pages_of(x, out).slice("row", 0, x.R), x.planes.take("place", places))

    def copy_of(self, t, shape, draws):
        if not isinstance(t, Region):
            return super().copy_of(t, shape, draws)
        p, (pages, along, _) = self.p, shape
        assert pages == t.shape[0] and along > 1, "a copy of one place a page would lose its masks: take more slots"
        members, drawn = [], draws[0].places.reshape(page=pages, a=along)
        drawn = p.copy(p.new("list", "drawn", drawn.per_card, page=fixed(pages), a=along), drawn)
        for x in t.members:
            J1, A, J2 = x.shape
            c = Table.__new__(Table)
            c.__dict__ = dict(
                vars(x),
                name=f"copy of {x.name}",
                shape=(J1 * J2, switched(along, A), 1),
                R=ROWS,
                align=ROWS,
                claims={},
                dense_claims=[],
                state="open",
                source=x,
            )
            c.pieces, c.places, c.switched = c, prod(c.shape), lambda n, A=A: switched(n, A)
            members.append(c)
        copy = Region(p, f"copy of {t.name}", members, pages, along, t.labels)
        copy.source, copy.draws, copy.drawn, copy.whole = t, draws, draws[0].places, copy
        p.emit("zero", {"out": copy.planes.buffer.name}, (), [copy.planes])
        for x, c in zip(t.members, members):
            J1, A, J2 = x.shape
            c.page, c.planes = x.page, copy.laid(c, True)[0]
            with p.only("model"):
                numbers = t.pages_of(x, drawn)
                c.along = p.index(
                    p.new("list", "drawn", drawn.per_card, **x.chunks, a=c.shape[1]),
                    terms=[(numbers, 1, t.shape[1], 1)],
                )
                a = c.along.reshape(j1=J1, j2=J2, a=c.shape[1])
                c.drawn = p.index(a.axes, steps={"j1": A * J2, "j2": 1}, terms=[(a, 1, 0, J2)]).reshape(place=c.places)
                p.copy(c.planes.slice("row", 0, x.R), x.planes.take("place", c.drawn))
        return copy


def movable(array):
    """The same array, which live sizes may index."""
    array.buffer.n = fixed(int(array.buffer.n))
    return array


def spelled(array, parts, axes):
    """The array, with finer axes in place of the parts of its chunks."""
    todo = list(axes.items())
    for part, n in parts.items():
        own = {}
        while prod(map(int, own.values())) < n:
            own.update([todo.pop(0)])
        array = array.split(part, **own)
    return array


def switched(n, along):
    """n, but empty if that size is."""
    if not is_roomy(along):
        return n
    masks = frozenset(like(mask, n) for mask in masks_of(along))
    return Size(n, n * bool(alive(along)), n, ((masks, n, n * bool(alive(along))),))


@cache
def like(mask, n):
    return Mask(f"{mask.name}/{n}", n, n * mask.unit.live, mask.unit)
