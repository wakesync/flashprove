# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""All of the far function that isn't a pair of query and key. rules.py has attention.

A slot is a chunk, and a request takes so many slots, its *parts*. The list chunks has the number request x parts + part of
each card's slots. Early and late parts lie side by side, so that all cards have as many pairs.
"""

from decimal import Decimal
from functools import cache
from math import prod

import numpy as np

from functions.exact import rules as exact
from functions.exact.format import GRID, HEAD, SCORE_UNIT
from functions.exact.rules import Exact
from functions.exact.sites import Sites
from functions.far.format import pushes
from functions.far.record import FAR_CHUNKS, sees_far
from functions.versions import VERSIONS
from plan.function import axes
from plan.tensors import sizes
from statement.turns import decimals

WIDE = exact.WIDE | {
    "slots": 2,
    "positions": 8192,
    "length": 16384,
    "ends": {"lines": 262144, "at_once": 1, "piece": 4096},
    "together": 8,
}
TOY = {"layers": 4, "slots": 2, "positions": 64}
ENGINE = {"weight_cosets": 4}
HEATS, HEAT_GRID = 256, -16  # one for each count of chunks; their pieces are multiples of this power of two


def in_units(x):
    return 2 * round(x * 2 ** (-HEAT_GRID - 1))


def slope(c):
    return Decimal(repr((c.get("late", {"slope": 0.1}) or {"slope": 0})["slope"]))


def heats(c):
    return [in_units(1 + Decimal(1 + k).ln() * slope(c)) for k in range(FAR_CHUNKS + 1)]


def public_words(layer, c={}):
    """What once.py ties a layer's words to: the heats that requests reach, and the turns' cosines, whose sines are 0.
    They have 16 bits and count 2^HEAT_GRID."""
    if not sees_far(layer, c):
        return {"far": 0, "heat": [1 << -HEAT_GRID] * HEATS}
    scale = in_units(2**-SCORE_UNIT / Decimal(2).ln() / Decimal(HEAD).sqrt())
    return {"far": 1, "heat": heats(c), "turn_q": scale, "turn_k": 1 << -HEAT_GRID}


def parts(c):
    """For each slot, card after card: its request, and its chunk's number there."""
    return divmod(np.array(c["chunks"]), c["length"] // c["positions"])


def hashed_bits(t):
    return (t.coded or t).planes


class HoldingSites(Sites):
    """A layer's tables that have .held set get a root of their own. Their bits wait on the host."""

    def __init__(self, F):
        super().__init__(F)
        self.leaving, self.staying = [], []

    def before_tick(self, ticking):
        def let_go(leaving=self.leaving):
            for array in leaving:
                p.call("await", writes={"out": array})
                p.drop(array)

        p, self.leaving = self.F.program, []
        self.F.after_hash.append(let_go)
        more, hashed = super().before_tick(ticking)
        if held := [t for t in hashed if hasattr(t, "held")]:
            if self.F.plan:
                self.F.engine.holds = True
            self.F.hash(*held)
        self.staying += [(hashed_bits(t), sizes(t.axes)) for t in held]
        return more, [t for t in hashed if t not in held]

    def after_tick(self):
        """Copies to the host go beside the next pass, which has no messages."""
        while self.staying:
            self.park(*self.staying.pop())

    def park(self, array, on=None):
        """It leaves in the next tick. Any later reader brings it back, and F.program.drop lets it go again."""
        p, args = self.F.program, {
            "key": "parked " + array.buffer.name,
            "rows": prod(n for a, n in (on or array.axes).items() if a.endswith(("slot", "span", "pos"))),
        }
        p.call("park", args, {"in": array})
        with p.recipe():
            p.call("unpark", args, writes={"out": array})
        self.leaving.append(array)

    def bring(self, *arrays):
        """Starts to fetch what was parked. Returns the step that waits for it."""
        arrays = [a for a in arrays if a not in self.leaving]
        self.F.program.emit("drop", {"buffer": None}, arrays, must="p")  # It only marks a use.
        return lambda: [self.F.program.call("await", writes={"out": a}) for a in arrays]


class Paired(Exact):
    """The exact function in the frame that it shares with the far one. It reads none of the words that this adds."""

    def __init__(self, config, **settings):
        super().__init__(config, **settings)
        F, header = self.F, self.F.program.header
        header["model"] = header["model"].replace("exact bf16", "bf16 paired") + f" far {VERSIONS['far']}" * bool(F.plan)
        F.bit_weights += ("/heard",)
        self.heats = axes(heat=HEATS, heat_piece=2)

    def layer_words(self):
        *first, sources = super().layer_words().items()
        return dict(first, heat=self.heats, far=self.numbers, sources=sources[1], heard=sources[1])

    def by_layer(self):
        c = self.config
        assert heats(c)[-1] < 2 << -HEAT_GRID
        return super().by_layer() | {"sees": [i for i in range(c["layers"]) if sees_far(i, c)], "warm": decimals(slope(c))}

    def fixed_turns(self):
        return ["bound", *super().fixed_turns(False)]

    def shut(self):
        return self.config["turns"] - 1  # It lacks its heat.


class Tokens(Paired):
    readers = exact.READERS | dict.fromkeys("qkv", "") | {"x": "q k middle"}
    sites_kind, tight = HoldingSites, 1

    def __init__(self, config, **settings):
        assert not config.keys() & {"layout", "passes"}, "far has one form"
        self.parts, slots = config["length"] // config["positions"], config["cards"] * config["slots"]
        order = (
            np.arange(self.parts).reshape(1, -1)
            if self.parts % 2
            else np.c_[: self.parts // 2, self.parts - 1 : self.parts // 2 - 1 : -1].reshape(1, -1)
        )
        self.chunks = (np.c_[: slots : self.parts] + order).reshape(config["cards"], -1)
        super().__init__(
            {"turns": config["positions"], "hashed": "x o v"} | config | {"chunks": self.chunks.ravel().tolist()},
            **settings,
        )
        c, F, (card, slot, span, pos) = self.config, self.F, self.T
        assert (
            c["length"] % c["positions"] == 0 == slots % self.parts
            and self.parts <= FAR_CHUNKS
            and c["turns"] == c["positions"]
        )
        F.short_weights = "/turn_q", "/heat"  # for the kernel's schedule
        last, self.part = axes(is_last=2), parts(c)[1]
        heated = F.public((card, slot, last, self.heats[0]), np.eye(HEATS, dtype=int)[np.c_[self.part, self.part + 1]])
        self.warming = (
            heated
            * F.public((span, pos, last), np.eye(2, dtype=int)[np.arange(1, c["positions"] + 1) // c["positions"]])
        ).sum(last)
        self.held, self.groups = [], None  # by layer, and by tick
        self.early = {
            f"layer{c['layers'] - 1 - i}/" for i in range(c.get("early", 0))
        }  # Their ticks count among the last.
        self.ticks_left = (
            len(self.early)
            + 1
            + (c["slots"] * c["positions"] // c["ends"].get("piece", c["positions"]) if c["ends"] else 1)
        )

    def qkv(self, n, w):
        """Each has its .site, and q and k have .carries: a bit for each entry whose size was rounded up to a power of 16."""
        F, C, heads = self.F, self.C, {"q": self.H, "k": self.source}
        *sites, value = (
            self.table("q", ["turned"], (self.H, C))
            + self.table("k", ["turned"], (self.source, C))
            + self.table("v", ["value"], (self.source, C))
        )
        self.held.append([])
        sums = {name: self.sums(name + "_sums", (heads[name], C)) for name in "qk"}
        (v := self.stored(value, (n.tensor * w["v"]).sum(self.D), self.source)).site = value
        F.call(
            "exact_qkv",
            {},
            n.reads | {name: w[name] for name in "qkv"},
            {name + "_sums": sums[name].buffers["distances"] for name in "qk"} | value.roles("v_") | {"v_out": v},
        )
        for name, site in zip("qk", sites):
            reads = {"sums": sums[name].buffers["distances"], "turn": self.word("turn_" + name)}
            turn = self.turn(reads["turn"])
            if name == "q":
                reads["heat"] = self.word("heat")
                turn *= (self.warming * reads["heat"]).sum(self.heats)
            plain = sums[name].equals((n.tensor * w[name]).sum(self.D)).at({C[3]: self.other})
            out = self.stored(site, (turn * plain).sum(self.other), heads[name])
            out.site, out.carries = site, F.buffer(f"{site.name}/carries", "raw", site.n // 8)
            F.call("exact_turn", {}, reads, {"out": out, "carries": out.carries})
            site.table.calls = [("exact_turn", {}, reads, site.roles())]
            yield out
        yield v

    def probe(self, n):
        if self.safeguard:
            self.due[0] += self.safeguard.probe(n)[1]

    @cache
    def all_words(self):
        w = super().all_words()
        for key, word in w.items():  # as once.py shows
            word.grid = {"heat": HEAT_GRID, "turn_q": GRID - HEAT_GRID, "far": 0, "heard": 0}.get(
                key.split("/")[1], GRID
            )
        return w

    def shut(self):
        pass

    def ends(self):
        from functions.far.ends import FarEnds

        return self.named(super().ends(FarEnds))

    def named(self, ends):
        """The line-up, for the kernel. The word bound tells of public_words."""
        c = pushes(self.config) | self.config
        more = (
            ends.piece,
            c.get("g", 32),
            int(bool(c.get("total"))),
            *(np.ravel(x["labels"])[0] for x in c["pushes"][:2]),
            c["offset"],
        )  # These are no part of the ID.
        words = self.F.lineup.split()
        self.F.lineup = " ".join(map(str, ["far", *words[1:10], *more, *words[11:]])) + "\n"
        return ends

    def is_far(self):
        """The layer's bit: whether its rows see earlier chunks."""
        return self.word("far").at({self.numbers: 0})

    def tick(self, *more):
        if self.prefix in {"last/", *self.early} and self.ticks_left:
            self.beside_last(self.ticks_left)
            self.ticks_left -= 1
        super().tick(*more)
        self.sites.after_tick()

    def beside_last(self, left):
        """A step ahead of each of the last ticks before the held tables', with the number of those that are left."""

    def bring_held(self):
        """Starts to fetch the next tables that close_held needs."""
        if not self.groups:
            n, held = self.config.get("together", 8), [tables for tables in self.held if tables[0] not in self.F.closed]
            self.groups, self.waits = [sum(held[i : i + n], []) for i in range(0, len(held), n)], []
        self.waits += [self.sites.bring(*map(hashed_bits, group)) for group in self.groups[len(self.waits) :][:1]]

    def close_held(self):
        if not self.groups:
            self.bring_held()
        for i, group in enumerate(self.groups):
            with self.F.tag("held"):
                self.waits[i]()
                self.bring_held()
                for t in (t for t in group if hasattr(t, "lay")):
                    t.lay()
                self.tick(*group)
        self.groups = None

    def run(self):
        F = super().run()
        with F.tag("last"):  # So that their roots fold, and all weights close.
            self.tick(
                *(t for t in F.tables if t not in F.closed and not hasattr(t, "held")),
                *(w for w in F.commitments if w not in F.closed),
            )
        self.close_held()
        return self.F


def planner(config, size="25MB", kind=Tokens):
    config = config | {"engine": ENGINE | config.get("engine", {})}
    return exact.planner(
        config,
        size,
        lambda c, toy, **engine: kind(
            c | ({key: c.get("toy_" + key, x) for key, x in TOY.items()} if toy else {}), toy=toy, **engine
        ),
    )


def short(config, size):
    return exact.planner(
        config | {"engine": ENGINE | config.get("engine", {})},
        size,
        lambda c, toy, **engine: Paired(
            c | ({"layers": c.get("toy_layers", TOY["layers"])} if toy else {}), toy=toy, **engine
        ),
    )
