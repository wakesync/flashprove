# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables that share their places, as a committed bit says (spec/MIXED.md, section 2)."""

from collections import defaultdict
from contextlib import contextmanager
from functools import partial
from itertools import combinations
from math import gcd
from types import SimpleNamespace
from typing import NamedTuple

from plan.draws import Draw
from plan.engine import Table, diagonal, numbered
from plan.equation import Summand
from plan.program import LIMBS, PRIME

UNIT = pow(2, -133, PRIME)


class Tenancy(NamedTuple):
    bit: int
    side: int
    idle: tuple  # an entry's planes

    @property
    def name(self):
        return f"{self.bit}:{self.side}"


def chunks(t):
    return t.places // t.shape[1]


def pages(tables):
    return max(sum(chunks(t) for t in tables if t.tenancy.side == side) for side in (0, 1))


def saved(real, tables):
    """Words if these are hashed, and else places."""
    return (
        sum(t.places * t.R**real for t in tables)
        - pages(tables) * max(t.shape[1] for t in tables) * max(t.R for t in tables) ** real
    )


def on_limbs(p):
    return p.const([UNIT << 64 * limb for limb in range(LIMBS)], limb=LIMBS)


def join_vacancies(e, held, vacancies):
    """For a one-time proof: (1 - s_T) x the limbs of a tensor are 0."""
    p, bits, claims = e.p, vacancies[0][1], []
    values, vacant = (p.field(name, i=len(vacancies)) for name in ("folds", "vacant"))
    on_limb, coins, s = (
        e.coins(limb=LIMBS),
        e.coins(i=values.size),
        p.sum("row", bits.file.reshape(row=bits.file.size), scale=UNIT),
    )
    for i, (w, _, bit, side) in enumerate(vacancies):
        x = held(w)
        a, b = p.sum("row", *(on_rows := (e.coins(each=True), e.eq_coins(row=x.axes["row"])))), e.eq_coins(
            col=x.axes["col"]
        )
        claims.append((a, b, by_column := p.limbsums(x, a), on_rows))
        p.sum(values.at(i=i), by_column, b, on_limb)
        p.sum(p.sum(vacant.at(i=i), s.at(row=bit), scale=2 * side - 1), scale=1 - side, add=True)
    e.sumcheck(
        [
            product := p.note(
                "vacancies",
                Summand([coins], [values, vacant]),
                vacancies=vacancies,
                claims=claims,
                on_limb=on_limb,
                coins=coins,
            )
        ]
    )
    on_bits = p.zero(p.field("weights", **s.axes))
    for i, ((w, _, bit, side), (a, b, by_column, _)) in enumerate(zip(vacancies, claims)):
        e.claim_rows(
            w.commitment.handle,
            w.part,
            a,
            p.sum("col", product.coefs[0], at := product.eq("i").at(i=i), b),
            by_column,
            on_limb,
        )
        p.sum(on_bits.at(row=bit), product.coefs[1], at, scale=2 * side - 1, add=True)
        side or e.constant(product.coefs[1], at)
    e.claim_rows(
        bits.commitment.handle, bits.part, on_bits.share("row", p.cards), p.const([1], col=1), None, on_limbs(p)
    )


class House(Table):
    """A page has 'outer' equal parts, and a tenant the first places of each. A real house has planes of its own."""

    def __init__(self, program, tenants, real, outer=1):
        along, R, used = max(t.shape[1] for t in tenants), max(t.R for t in tenants), [0, 0]
        super().__init__(program, f"house of {tenants[0].name}", (pages(tenants), along, 1), R, 1)
        self.tenants, self.real, self.outer, self.coded_tenants = tenants, real, outer, False
        assert not any(t.keeps_chunks for t in tenants)
        self.grain = gcd(*map(chunks, tenants))
        for t in tenants:
            t.house, t.page = self, used[t.tenancy.side]
            used[t.tenancy.side] += chunks(t)

    def own(self, t, array, axis="j1"):
        """A tenant's pages."""
        return array.slice(axis, t.page, chunks(t))

    def along(self, t, array):
        return array.split("a", outer=self.outer, a=self.shape[1] // self.outer).slice("a", 0, t.shape[1] // self.outer)


class Tenants:
    """A mixin for an engine with advice."""

    def __init__(self, program, **settings):
        super().__init__(program, **settings)
        program.shared_places = True
        self.owed, self.opened, self.held_back = [], False, None  # terms y s_T, as (bit, side, factors of y, scale)

    def give_bits(self, w):
        """The weight has one column, and has been fetched."""
        p, self.bits, self.kept = self.p, w, {w.commitment.name}
        n = w.array.size
        self.s, self.on_bits = p.field("tenants", bit=n, side=2), p.zero(p.field("weights", bit=n))
        p.sum(self.s.at(side=0), w.array.reshape(bit=n), scale=UNIT)
        p.sum(p.sum(self.s.at(side=1), self.s.at(side=0), scale=-1), add=True)

    def live(self, t):
        return self.s.at(bit=t.tenancy.bit, side=t.tenancy.side)

    @contextmanager
    def only_live(self, t):
        """For lines of the prover's."""
        p, start, waiting = self.p, len(self.p.lines), self.p.waiting
        p.waiting = None
        yield
        p.waiting = waiting
        for line in (line for line in p.lines[start:] if line.op != "const"):
            line.fields["tenant"] = t.tenancy.name

    def idle_rows(self, t, **axis):
        return self.p.const([*t.tenancy.idle * t.slots, *[0] * (t.R - t.slots * t.width)], **axis or {"row": t.R})

    def padded(self, t, array, n):
        """An array on a tenant's a, on those of its pages."""
        if array.axes["a"] == n:
            return array
        out = self.p.zero(self.p.field("padded", **array.axes | {"a": n}))
        self.p.copy(own := t.house.along(t, out), array.split("a", outer=own.axes["outer"], a=own.axes["a"]))
        return out

    # Houses

    def houses(self, tick):
        return [t for t in tick.tables if isinstance(t, House)]

    def housed(self, tables, hashed):
        groups = defaultdict(list)
        for t in (t for t in tables if t.tenancy and (t.coded or not t.words)):
            groups[t.tenancy.bit, bool(t.coded), t in hashed and not t.coded].append(t)
        for (_, coded, real), own in groups.items():
            own = max(
                (some for n in range(1, len(own) + 1) for some in combinations(own, n)),
                key=lambda some: (saved(real, some), saved(True, some)),
            )
            if own[1:]:
                house = self.p.note("house", House(self.p, [*own], real))
                house.coded_tenants = coded
                self.lay(house)

    def lay(self, house):
        if house.real:
            planes = self.p.zero(house.planes).split("place", j1=house.shape[0], a=house.shape[1])
            for t in house.tenants:
                out = house.along(t, house.own(t, planes).split("j1", **t.chunks)).slice("row", 0, t.R)
                with self.only_live(t):
                    self.p.copy(
                        out, t.planes.split("place", j1=t.shape[0], outer=house.outer, a=out.axes["a"], j2=t.shape[2])
                    )

    def tenants_of(self, tables):
        return [x for t in tables for x in getattr(t, "tenants", [t])]

    def begin_tick(self, tables, last=False, hash=()):
        self.housed(tables, hash)
        tables = [*dict.fromkeys(getattr(t, "house", t) for t in tables)]
        hash = [*dict.fromkeys(t if t.coded else getattr(t, "house", t) for t in hash)]
        copies = super().begin_tick(tables, last, hash)
        for t in self.tenants_of(self.houses(self.tick)):
            t.state = "ticking"
        return self.tenants_of(copies)

    def end_tick(self, *steps):
        for t in self.tenants_of(self.houses(self.tick)):
            t.state = "closed"
            self.waiting.discard(t)
        copies = super().end_tick(*steps)
        if self.held_back and not (self.owed or self.houses(self.before)):
            p, rows = self.p, self.on_bits.rename(bit="row").share("row", self.cards)
            self.claim_rows(self.held_back, self.bits.part, rows, p.const([1], col=1), None, on_limbs(p))
            super().open_weights(p.note("tenants", self.held_back, weights=self.on_bits))
            self.held_back = self.on_bits = None  # So no later term is lost.
        return self.tenants_of(copies)

    def open_weights(self, c):
        if c.keep in self.kept:
            self.held_back = c
        else:
            super().open_weights(c)

    # Steps 1, 4 and 5

    def number_places(self, tick):
        count = super().number_places(tick)
        for t in self.tenants_of(self.houses(tick)):
            t.first, t.blocks = t.house.first + t.page * t.house.blocks * self.settings.block, t.house.blocks
        return count

    def kinds(self, tick):
        return [x for t in tick.tables for x in (t, *getattr(t, "tenants", ()))]

    def with_words(self, tick):
        return [x for t in tick.tables for x in (t.tenants if getattr(t, "coded_tenants", False) else [t])]

    def listed(self, tick):
        found = []
        self.p.zero(tick.grams.all)
        for t in self.kinds(tick):
            if house := getattr(t, "house", None):
                A = house.shape[1]
                planes, shape = (
                    (house.planes.slice("place", t.page * A, chunks(t) * A), (chunks(t), A, 1))
                    if house.real
                    else (t.planes, t.shape)
                )
                t.G = tick.grams.add(row=planes.axes["row"], col=planes.axes["row"])
                found.append(
                    SimpleNamespace(
                        tenant=t,
                        planes=planes,
                        shape=shape,
                        G=t.G,
                        first=t.first,
                        more={"tenant": t.tenancy.name, "pitch": t.blocks * self.settings.block},
                    )
                )
            else:
                t.G = tick.grams.add(row=t.R, col=t.R)
                found += [t] * (not isinstance(t, House))
        return found

    def numbered_line(self, tick):
        super().numbered_line(tick)
        for t in self.houses(tick) if self.p.lines[-1].op == "sums" else ():  # for the audit
            t.told = dict(
                name=t.planes.buffer.name,
                first=t.first,
                pages=t.shape[0],
                A=t.shape[1],
                R=t.R,
                G=t.G.offset,
                tenants=[x.planes.buffer.name for x in t.tenants],
            )
            self.p.lines[-1].fields.setdefault("houses", []).append(t.told)

    def read_table(self, tick, t):
        if not isinstance(t, House):
            return super().read_table(tick, t)
        assert not any(x.claims for x in t.tenants) and (t.real or not t.claims)
        counts = [
            max(x.late_claims + len(x.dense_claims) for x in t.tenants if x.tenancy.side == side) for side in (0, 1)
        ]
        t.z = tick.readings.add(claim=(own := 1 + len(t.claims) + t.late_claims) + sum(counts), **t.chunks, row=t.R)
        self.p.clear(t.z.slice("claim", first := own * t.real, t.z.axes["claim"] - first))
        t.told |= dict(z=[t.z.buffer.name, t.z.offset, t.z.size], claims=[own, *counts])
        for x in t.tenants:
            z = t.own(x, t.z.at(j2=0)).slice("row", 0, x.R)
            x.claimed = (
                "claim",
                own - 1 + counts[0] * x.tenancy.side,
                1 + counts[x.tenancy.side],
            )  # Its number 0 is another's.
            x.z, x.z0 = z.slice(*x.claimed).split("j1", **x.chunks), z.at(claim=0).rename(j1="chunk")
            x.among = lambda array, x=x: t.own(x, t.among(array), "chunk")
        if t.real:
            self.read_subsets(tick, t, [(c.wa, c.wl, t.z.at(claim=i)) for i, c in numbered(t)])
        for x in t.tenants * (not t.real):
            with self.only_live(x):
                self.read_subsets(tick, x, [])

    def readers(self, tick):
        for t in tick.tables:
            for x in () if getattr(t, "real", True) else t.tenants:
                with self.only_live(x):
                    yield x
            yield from [t] * getattr(t, "real", True)

    def entry_rules(self, t):
        if not isinstance(t, House):
            return super().entry_rules(t)
        p, coin = self.p, self.coins()
        with p.tag("blank"):
            for x in p.note("blank", t, coin=coin), *t.tenants:
                self.term(diagonal(x.G), coin, scale=1 if x is t else -1)
            coin = p.sum("", coin)
        for x in t.tenants:
            for i, c in numbered(x):
                self.term(x.z.at(claim=i), c.theta)
            for i, c in enumerate(x.dense_claims, 1 + len(x.claims)):
                self.term(p.copy(x.z.at(claim=i), c.values), c.theta)
            idle = x.tenancy.bit, 1 - x.tenancy.side
            p.sum(
                t.G.slice("row", 0, x.G.axes["row"]).slice("col", 0, x.G.axes["row"]), p.copy("row col", x.G), add=True
            )
            p.sum(
                x.G.slice("row", 0, x.R).slice("col", 0, x.R),
                self.s.at(bit=idle[0], side=idle[1]),
                self.idle_rows(x),
                self.idle_rows(x, col=x.R),
                scale=32 * x.places,
                add=True,
            )
            super().entry_rules(x)
            self.owed.append((*idle, [coin], 32 * self.cards * x.places * x.slots * sum(x.tenancy.idle)))

    # Step 6

    def add_own(self, tick, linear, on_z):
        for x in self.tenants_of(self.houses(tick)):
            x.omega, x.on_claim = x.house.own(x, x.house.omega), x.house.on_claim.slice(*x.claimed)

    def weights_of(self, x):
        """Its claims' factors on (a, lane)."""
        return [
            *([x.on_claim.at(claim=i), c.wa, c.wl] for i, c in numbered(x)),
            *([x.on_claim.at(claim=i), c.v] for i, c in enumerate(x.dense_claims, 1 + len(x.claims))),
        ]

    def row_weights(self, tick):
        """The idle entries' terms leave here."""
        p, (lam, on_card), totals = self.p, super().row_weights(tick), {}
        for x in self.tenants_of(self.houses(tick)):
            f, idle, n = (
                p.sum("", lam.slice("row", 0, x.R), self.idle_rows(x)),
                (x.tenancy.bit, 1 - x.tenancy.side),
                32 * self.cards * x.places,
            )
            self.owed += (*idle, [x.k.at(i=0), f, f], n), (*idle, [x.k.at(i=1), f], n)
            f = p.sum("", f, p.sum("", on_card), p.sum("", x.omega))
            for on_claim, *weights in self.weights_of(x):
                for key, a in (((a.buffer, a.offset, a.size), a) for a in weights):
                    totals[key] = totals.get(key) or p.sum("", a)
                self.owed.append((*idle, [f, on_claim, *(totals[a.buffer, a.offset, a.size] for a in weights)], 1))
        return lam, on_card

    def for_lanes(self, tick, t):
        if not (x := getattr(t, "tenant", None)):
            return super().for_lanes(tick, t)
        p, house, A = self.p, x.house, t.shape[1]
        with self.only_live(x):
            v = p.sum("a lane", house.on_claim.at(claim=0), tick.on_subsets.slice("a", 0, A))
            own = house.along(x, v) if house.real else v
            for coef, dense in self.weights_of(x)[len(x.claims) :]:
                p.sum(
                    own, coef, dense.split("a", outer=house.outer, a=own.axes["a"]) if house.real else dense, add=True
                )
            claims = [
                *((c.wa, c.wl) for c in house.claims.values()),
                *((self.padded(x, c.wa, A), c.wl) for c in x.claims.values()),
            ]
            mix = p.sum(p.field("mix", claim=1 + len(claims)))
            for first, y in (1, house), (1 + len(house.claims), x):
                y.claims and p.copy(
                    mix.slice("claim", first, len(y.claims)), y.on_claim.slice("claim", 1, len(y.claims))
                )
        return t.planes, t.shape, p.sum(p.copy("i", house.k), x.k, add=True), x.omega, v, mix, claims

    def hide(self, array):
        super().hide(array)
        self.hiding[array.buffer].squares = bool(self.tick and self.houses(self.tick))

    def weigh_kind(self, tick, t, coef, on_cards):
        super().weigh_kind(tick, t, coef, on_cards)
        if not isinstance(t, House):
            return
        p, n = self.p, t.blocks * self.settings.block
        linear, squares = self.hidden(t.u, partial(self.at_opening, tick, t, coef)), t.u.but(
            buffer=p.twins[self.weight(t.u, 2).buffer]
        )
        for x in t.tenants:
            assert not self.advice.hurries(x)
            wa = p.zero(p.field("weights", a=x.shape[1]))
            for factors in self.weights_of(x):
                p.sum(wa, *factors, tick.eq_lane, add=True)
            x.wa, x.mask = self.padded(x, wa, n), self.padded(x, p.const(1).repeat(a=x.shape[1]), n)
            with self.only_live(x):
                k = p.sum("i", self.live(x), coef, x.k)
                p.sum(
                    t.own(x, linear),
                    p.sum("side j1 j2", self.live(x), on_cards, x.omega),
                    self.on_blocks(x.wa),
                    add=True,
                )
                for out, power in (linear, 1), (squares, 0):
                    p.sum(t.own(x, out), k.at(i=power), self.on_blocks(x.mask), add=True)

    def at_opening(self, tick, house, coef, s):
        p, self.opened = self.p, True
        at = tick.at = getattr(tick, "at", None) or self.at_u(tick, s)
        for x, on_block in zip(house.tenants, self.over_chunks(at, tick.on_side, house.tenants)):
            wa, mask = (p.sum("block", at.low, a.split("a", block=x.blocks, i=at.low.size)) for a in (x.wa, x.mask))
            k = p.sum(p.sum("", s.coefs[1], x.k.at(i=1)), s.squares.coefs[1], x.k.at(i=0), add=True)
            self.owed += (*x.tenancy[:2], [s.coefs[1], on_block, wa], 1), (
                *x.tenancy[:2],
                [coef, k, p.sum(p.field("pages", block=x.blocks), house.own(x, at.of(house))), mask],
                1,
            )

    def reduce(self, *args, **named):
        super().reduce(*args, **named)
        if self.opened:
            p, owed, self.owed, self.opened = self.p, self.owed, [], False
            low, high = min(bit for bit, *_ in owed), max(bit for bit, *_ in owed)
            with p.tag("tenants"):
                y = p.zero(p.field("owed", bit=high + 1 - low, side=2))
                for bit, side, factors, scale in owed:
                    p.sum(y.at(bit=bit - low, side=side), *factors, scale=scale, add=True)
                self.sumcheck(
                    [s := p.note("owed", Summand([y], [self.s.slice("bit", low, y.axes["bit"])]), owed=owed, first=low)]
                )
                on_side = p.sum("side", s.coefs[0], s.eq("side"))
                p.sum(
                    self.on_bits.slice("bit", low, y.axes["bit"]),
                    s.eq("bit"),
                    on_side,
                    p.const([1, -1], side=2),
                    add=True,
                )
                self.constant(on_side.at(side=1), s.eq("bit"))

    # Step 7

    def cut(self, t):
        return (1, 0) if hasattr(t, "house") else super().cut(t)

    def copy_of(self, t, shape, draws):
        if not isinstance(t, House):
            return super().copy_of(t, shape, draws)
        toss, m, copies = draws[0].toss, t.shape[0] // shape[0], []
        self.p.lines[-1].must = "p"  # for the audit
        for x in t.tenants:
            assert x.shape[1] % toss.g == 0 or x.shape[1] == t.shape[1], f"a group passes the end of {x.name}"
            d = Draw(toss, x, 0, f"drawn on side {x.tenancy.side}")
            copies.append(copy := super().copy_of(x, (chunks(x) // m, d.places.size * m // chunks(x), 1), [d]))
            copy.tenancy, copy.source = x.tenancy, None if x.coded else x
        copy = self.p.note("house", House(self.p, copies, True, m * toss.times), of=t)
        copy.whole, copy.source, copy.draws, copy.coded_tenants = (
            copy,
            None if t.coded_tenants else t,
            draws,
            t.coded_tenants,
        )
        self.lay(copy)
        return copy
