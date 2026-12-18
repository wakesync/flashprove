# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's attention (FUNCTION.md).

python3 -m functions.far.rules PROGRAM SETUP [setting=value ...] [a size]
"""

import sys
from types import SimpleNamespace

import numpy as np

from functions.exact.rules import SIZES, settings
from functions.exact.sites import ROWS, two
from functions.far import format, tokens
from functions.far.format import *
from functions.far.link import Link
from functions.far.run import Layer, Pairs
from functions.far.tokens import Tokens, hashed_bits, parts
from plan import chain
from plan.chain.carry import Residues
from plan.chain import Function
from plan.equation import RARE
from plan.function import axes
from plan.tensors import Virtual, flat, size

WIDE = tokens.WIDE | {"strips": 4, "together": 17, "settled": 4}
ENGINE = {"work": 11, "lanes_work": 19, "fold_work": 20, "position_bits": 109}
LENGTHS = {  # g; a lot's pages and the seats of a part, near and far; the price of a byte
    2**14: (256, [3, 6], [8, 6], 94_000),
    2**15: (256, [3, 6], [12, 6], 86_000),
    2**16: (512, [3, 6], [10, 6], 150_000),
    2**17: (512, [2, 6], [10, 6], 120_000),
}
WITH_LINES = {
    2**14: ([5, 6], [8, 6]),
    2**15: ([5, 6], [24, 3]),
    2**16: ([5, 6], [28, 3]),
    2**17: ([5, 3], [15, 6]),
}  # lots, for engine={"chain": {"slots": 23}}
FOUR = {2**14: 52_000, 2**15: 47_000, 2**16: 78_000, 2**17: 72_000}  # prices with four cosets of the weights
MANY_ROUNDS = dict(round_bits=122)  # These searches are long.
TOTAL = {
    2**16: (256, [2, 6], [8, 6], [6, 0]),
    2**17: (256, [1, 6], [5, 6], [28, 10]),
}  # its g, lots, and those that are parked
TOY = {"g": 16, "strips": 2, "labels": [43520, 7680], "offset": 8192, "lots": {"near": [4, 1], "far": [8, 2]}}


class Far(Tokens):
    format, function_kind, link_kind, pairs_kind = format, Function, Link, Pairs
    readers = Tokens.readers | {"v": "keys", "keys": "", "x": "q k v middle"}

    def __init__(self, config, **settings):
        SITES["far_mixed"].words = config.get("mixed_words", 4)  # Only the prover's memory depends on it.
        super().__init__({"hashed": "x o"} | config | pushes(config), **settings)
        F, (card, slot, *_), self.coding = self.F, self.T, Codes(config)
        self.spare, self.home = axes(spare=32), (F.another_card("home"), axes(home_slot=slot.size))
        self.pairs, self.played, self.layers, self.link = None, False, [], self.link_kind(self, self.config["strips"])
        request, part = parts(self.config)
        self.to_first = F.map(
            (card, slot), self.home, [np.flatnonzero((request == r) & (part == 0))[0] for r in request]
        )

    def hold(self, name, place, slots, lanes, fields, chunk=()):
        t = self.F.table(self.prefix + name, place, slots, lanes, fields, chunk, hashed=True, rows=ROWS)
        t.held = True
        self.sites.unhashed.append(t)
        self.held[-1].append(t)
        return t

    def codes(self, x, side, heads, lifts):
        """The table, with its forms. Stores are tied to it by their cells, which the rule of a block fixes."""

        def make(**more):
            F.call(
                "far_codes",
                {"side": side, "abreast": t.abreast} | more,
                {"in": x, "carries": x.carries, "lifts": lifts},
                tied | {"bits": t.coded.planes},
            )

        F, outer, coding = self.F, (heads, self.C[:2]), self.coding
        t = self.hold(side + "_codes", (self.T[1:], outer), (), self.C[2:], coding.fields, outer)
        t.forms_of = forms = SimpleNamespace(**coding.read(t, side))
        F.code_bits(t, coding.hashed(t))
        tied, squared = (
            {name: F.stored(f"{t}/{name}", getattr(forms, name), t.axes, digits) for name, digits in x.items()}
            for x in (TIED, coding.squared)
        )
        t.looks = F.buffer(f"{t}/looks", "raw", 2 * x.site.n)
        if F.plan:
            t.coded.make = make
            F.program.coded |= {
                a.array.buffer: (t.looks.buffer, {"side": side, "part": part, "codes": t.looks.buffer.name})
                for part, a in squared.items()
            }
        t.lay = lambda: F.call(
            "far_lay",
            {"side": side, "abreast": t.abreast},
            {"bits": t.coded.planes},
            squared | {"table": t, "looks": t.looks},
        )
        size, level = (self.cell(x.site, name, t.axes) for name in ("size", "level"))
        F.rule(tied["mantissa"] * tied["power"] - forms.lacking - size)
        F.settle(*tied.values())
        t.exponent, t.square = 4 * level + forms.exponent - 127 + coding.least[side], (
            squared["scale"] * squared["top"]
        ).sum(self.C)
        return t

    def cell(self, site, name, axes):
        (a := Virtual("cell", site.forms[name], axes)).role = "cell"
        return a

    def reach(self, q, k, tops, picks):
        """Returns the held tables, and the call that must follow far_attend."""
        F, H, source, (card, slot, span, pos) = self.F, self.H, self.source, self.T
        rows, keys = (
            self.hold(name, (slot, span, on), (), pos, fields, on)
            for name, on, fields in (("rows", H, self.coding.queries), ("keys", source, KEYS))
        )
        copies = self.hold("copies", H, source, self.spare, {"on": 1, "far": 1})
        F.exact(copies.on - self.word("heard"), by=q.site.table)
        F.exact(copies.far - self.is_far(), by=q.site.table)
        picked, lifts = copies.on.at({self.spare: 0}), {
            side: F.buffer("lifts", "list", (self.T, on)) for side, on in (("q", H), ("k", source))
        }
        call = (
            "far_reach",
            {"abreast": {"rows": rows.abreast, "keys": keys.abreast}},
            {"q": q, "k": k, "tops": tops, "sources": self.word("heard"), "far": self.word("far")},
            {"rows": rows, "keys": keys, "copies": copies, "q_lifts": lifts["q"], "k_lifts": lifts["k"]},
        )
        queries, others = self.codes(q, "q", H, lifts["q"]), self.codes(k, "k", source, lifts["k"])
        lift, live = keys.lift - self.coding.lift_zero, picked.sum(source)
        F.rule(queries.exponent + (picked * lift).sum(source))
        F.rule(others.exponent - lift)

        # These bound the labels, and join when the held tables tick.
        rows.never(rows.plus, rows.minus)
        rows.never(*[rows.plus + rows.minus + rows.left - self.coding.reach] * 2)
        first = len(F.waiting)
        F.rule(live * (live - 1))
        F.rule(queries.square - rows.square)
        F.rule(others.square + keys.room - keys.longest)
        F.rule((picked * keys.longest).sum(source) * rows.square + rows.room - rows.left * rows.left * 2**REACH_UNIT)
        self.same_in_request(keys)
        bounding = [a for a, _ in F.waiting[first:]]
        self.same_copies(copies)
        return (
            SimpleNamespace(
                tables=[queries, others, rows, keys, copies],
                bounding=bounding,
                same=[a for a, _ in F.waiting[-2:]],
                parked=[*map(hashed_bits, (queries, others, rows, copies))],
                q=queries,
                k=others,
                rows=rows,
                copies=copies,
                picked=picked,
                live=live,
                picks=picks,
                far=copies.far.at({(H, source, self.spare): 0}),
            ),
            call,
        )

    def same_in_request(self, keys):
        card, slot, span, pos = self.T
        for a in keys.lift, keys.longest:
            self.F.rule(a - (self.to_first * a.at({span: 0, pos: 0}).at({(card, slot): self.home})).sum(self.home))

    def same_copies(self, copies):
        """The link reads those of several cards, so this is a bounding rule too."""
        for name in "on", "far":
            self.F.rule(getattr(copies, name) - getattr(copies, name).at({self.F.card: 0}))

    def mean(self, t, total):
        """The rules of a row's factor. total is the factor times the weights' total."""
        one = two(-MEAN_GRID - WEIGHT_GRID)
        self.F.exact(t.factor - t.above - two(-MEAN_GRID))
        self.F.exact(total + t.under - one)
        self.F.exact(t.factor * (t.under + t.over + 1) + t.under - one)

    def least(self, t, total, pairs):
        """A factor of one word shows that r is the least."""

    def attention(self, q, k, v):
        F, H = self.F, self.H
        t, [mixed] = self.words("query", "total" if self.config.get("total") else "query", "", H), self.table(
            "o", ["far_mixed"], (H, self.C)
        )
        tops, picks, sources = (
            F.buffer("tops", "list", size(flat((self.T, H))) // F.card.size * self.pairs_kind.top_words),
            F.buffer("picks", "list", H),
            self.word("heard"),
        )
        held, reach = self.reach(q, k, tops, picks)
        total, mix = (pairs := Layer(self, held, v)).sums
        self.mean(
            t, t.factor * total * two(-WEIGHT_GRID) + t.factor * (1 - sources.sum(self.source)) * two(-WEIGHT_GRID)
        )
        self.least(t, total + 1 - sources.sum(self.source), pairs)
        o = self.stored(mixed, t.factor * two(MEAN_GRID) * mix)
        pairs.reads = mixed.roles() | {"words": t.table, "picks": picks}
        F.call(
            "far_attend",
            {},
            {"q": q, "k": k, "v": v, "sources": sources, "far": self.word("far")},
            pairs.reads | {"out": o, "tops": tops},
        )
        F.call(*reach)
        held.pairs, held.values = pairs, v.array
        self.layers.append(held)
        return o

    def tick(self, *more):
        super().tick(*more)
        if self.F.plan and self.layers and not (held := self.layers[-1]).pairs.keys:
            self.fold_values(held)

    def fold_values(self, held):
        """The run reads v only under the weights that its layer's tick has left."""
        F, r = self.F, held.pairs
        w = self.sites.words(r.name + "/keys", {"sum": 13}, self.T, self.source)
        w.table.held, w.table.aside, held.keys, held.values = True, True, w.table, w.table.planes
        F.call("far_values", {}, {"v": r.v, "c": r.carried.c}, {"table": w.table})
        F.exact(
            rule := w.sum - 2**KEY_ZERO - (Residues(r.features, r.carried.c) * r.v * two(-GRID)).sum(self.C),
            by=r.v.site.table,
        )
        rule.aside = True  # It only serves the proof.
        r.keys_rule = rule
        r.keys = (held.picked * (w.sum - 2**KEY_ZERO)).sum(self.source)

    def beside_last(self, left):
        """Tables come from the host during one tick, and go to their heads' cards before the next."""
        F = self.F
        if self.played:  # With few layers, ticks are left after the run.
            return
        if not self.pairs:
            self.pairs, self.coming, self.brought = self.pairs_kind(self), [], 0
        with F.tag("hold"):
            while self.coming and self.prefix == "last/":  # A layer's tick has no room for the store.
                arrived, group = self.coming.pop(0)
                arrived()
                for layer, held in group:
                    self.pairs.hold(layer, held)
                    for array in held.parked:
                        F.program.drop(array)
            count = -(-(self.pairs.layers - self.brought) // max(left, 1))
            if group := list(enumerate(self.pairs.held()))[self.brought : self.brought + count]:
                self.brought += len(group)
                values = [held.values for _, held in group]
                self.coming.append(
                    (self.sites.bring(*(array for _, held in group for array in held.parked), *values), group)
                )

    def play(self):
        F = self.F
        while not self.pairs or self.coming or self.brought < len(self.pairs.held()):
            self.beside_last(0)
        pairs, self.pairs, self.played = self.pairs, None, True
        for held in pairs.held() * bool(F.plan):
            self.held[self.layers.index(held)].append(held.keys)
        with F.tag("run"):
            for _ in range(
                2 if F.plan and F.engine.advice else 0
            ):  # The head's advice is gathered here, so that its roots don't stay through the run.
                F.tick()
            self.due[0] += pairs.prove()
        for layer, held in enumerate(pairs.held() * bool(F.plan)):
            held.k.lay = lambda lay=held.k.lay, layer=layer, held=held: (lay(), pairs.join_soon(layer, held))

    def close_held(self):
        self.play()
        super().close_held()


def planner(config, size="25MB"):
    kind = Far
    if config.get("total"):
        from functions.far.total import Total

        kind, config = Total, config | {"strips": 1}
    if config.get("toy"):
        return tokens.planner(config | TOY, size, kind)
    g, near, far, price = LENGTHS[max(config["length"], min(LENGTHS))]
    cosets = config.get("engine", {}).get("weight_cosets", tokens.ENGINE["weight_cosets"])
    price = price if cosets == 1 else FOUR.get(config["length"], price)
    price = price * (12 if config.get("thin") else 10) // 10  # The tape and the advice take 1.2 MB.
    rare = config.get("total")  # Its errors add little to the first program's.
    engine = {"byte_price": 3 * price} if rare else ENGINE | {"byte_price": price}
    if config["length"] > 2**16:
        engine |= {"largest_code": 2**20}  # The card has no room to keep code words.
    if rare:
        engine |= RARE | {"chain": chain.RARE, "pool": 6144}
    elif g > 256:
        engine |= {"chain": MANY_ROUNDS}
    if config.get("engine", {}).get("chain", {}).get("slots"):
        near, far = WITH_LINES[config["length"]]
    if rare:
        config = config | {"together": 6, "settled": 1}
    if rare and config["length"] in TOTAL:
        (g, near, far, again), config = TOTAL[config["length"]], {"takes_at_once": True} | config
        engine |= {"chain": engine.get("chain", {}) | {"again": again, "lends": True}}
    if config.get("thin") and not rare:  # The advice ticks too.
        config = config | {"together": 13}
    config = (
        {"tight": 0, "early": 3, "uploads_from": 2, "mixed_words": 3 if config["length"] <= 2**15 else 4}
        if not rare
        else {"tight": 1}
    ) | config
    config = ({"uploads": [0], "gates": 6} if not rare and config["length"] <= 2**16 else {}) | config
    return tokens.planner(
        {"g": g, "lots": {"near": near, "far": far}} | config | {"engine": engine | config.get("engine", {})},
        size,
        kind,
    )


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[3:]), *SIZES.keys() & sys.argv).run()
    F.finish(sys.argv[1], setup=sys.argv[2])
    print(F.report())
