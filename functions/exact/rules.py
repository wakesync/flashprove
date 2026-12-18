# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's rules and schedule (FUNCTION.md).

    python3 -m functions.exact.rules PROGRAM SETUP [setting=value ...] [a size]

One program serves all models that fit its frame (frame.py). Prove it with --defer.
"""

import json
import sys
from dataclasses import dataclass
from functools import cache

import numpy as np

from functions.ends.layout import Layout, tiles, with_rows
from functions.exact import format
from functions.exact.format import *
from functions.exact.sites import Sites, Sums, two
from functions.versions import rules
from plan import codes, equation
from plan.extra import extra
from plan.function import Function, axes
from plan.memory import lanes_bytes
from plan.tensors import Table, flat, size
from statement import turns
from statement.choices import fixes
from statement.fixed import STRICT, has_menu, pin_words, strict

# Without ends, the first stream is a committed file, and the last is only hashed.
WIDE = {
    "cards": 8,
    "slots": 13,
    "positions": 1024,
    "layers": 51,
    "width": 6144,
    "heads": 48,
    "sources": 16,
    "neurons": 9216,
    "experts": 152,
    "everywhere": True,
    "ends": {"lines": 262144, "at_once": 7},
    "safeguard": {},
}
TOY = {
    "cards": 2,
    "layers": 2,
    "width": 128,
    "heads": 4,
    "sources": 2,
    "neurons": 128,
    "experts": 4,
    "ends": {"lines": 2048, "at_once": 1},
}
SIZES = {
    "25MB": equation.SMALLEST
    | {
        "weight_running": 4 * 239_075_328,
        "running_width": 1024,
        "copy_along": 2048,
        "byte_price": 73_000,
        "position_bits": 109,
        "weight_cosets": 4,
        "narrow": 3,
        "halved": True,
    }
    | equation.LEAN
}

# Each table of entries, with the others of its layer whose sums read it. Those that aren't hashed are prescribed.
READERS = {
    "scores": "",
    "neurons": "",
    "routed_neurons": "",
    "q": "scores",
    "kv": "scores",
    "middle": "neurons routed_neurons",
    "o": "middle",
    "x": "q kv middle",
}
HASHED = "x o"
# By how tight memory is. The experts' down, up and gate may wait for so many late sum-checks of the tick before: it needs the memory.
UPLOADS = [6, 0], [100, 2], [100, 0, 0]


@dataclass
class Normed:
    """A norm's output, which is never rounded or stored."""

    x: object
    gain: object
    words: object
    reads: dict

    @property
    def tensor(self):
        return self.x * self.words.factor * self.gain * two(NORM_GRID)


class Exact:
    format, readers, sites_kind, function_kind = format, READERS, Sites, Function
    tight = 2  # for the longest slots

    def __init__(self, config, **settings):
        self.config = c = {"turns": turns_of(config)} | config | {"taken": None}
        assert (
            c["positions"] <= c["turns"] <= LONGEST
            and c["experts"] <= EXPERTS
            and max(2 * c["width"], 2 * c["neurons"], c["heads"] * HEAD) < 2**15
        )
        steps = {"width": 128, "neurons": 128, "positions": 32, "heads": 4, "experts": c["cards"]}
        assert not any(c[key] % step for key, step in steps.items()), f"sizes must be multiples of {steps}"
        self.F = F = self.function_kind(
            "exact",
            c["cards"],
            config=with_rows(c) | self.format.config() | {"private": "config"},
            exact=True,
            limbs=4,
            **settings,
        )
        self.shape = shape = [
            c[key] for key in ("layers", "width", "heads", "sources", "neurons", "experts", "turns")
        ] + [c["ends"] and c["ends"]["lines"]]
        self.alone = alone(c)
        assert not any(n % 128 or n >> 15 for n in self.alone)
        self.routed = [i for i, n in enumerate(self.alone) if not n]
        shape += ["experts in every layer"] * c.get("everywhere", False) + ["idle heads"] * c.get("idle", False)
        shape += [f"{key} {c[key]}" for key in ("alone", "sees", "late") if key in c]
        F.bit_weights = "/sources", "/unused", *["/awake"] * c.get("idle", False)
        self.sites = self.sites_kind(F)
        self.describe()

        spans, (queries, keys) = with_rows(c)["positions"] // 32, tiles(with_rows(c))
        self.T = _, _, span, pos = (F.card, *axes(slot=c["slots"], span=spans, pos=32))
        self.D = axes(d1=c["width"] // 128, d2=2, d3=2, d4=32)
        self.H = axes(h1=c["heads"] // 4, h2=2, h3=2)
        self.C = axes(c1=2, c2=2, pair=16, side=2)
        self.N = axes(n1=c["neurons"] // 128, n2=4, n3=32)
        self.E = axes(holder=c["cards"], expert=c["experts"] // c["cards"])
        self.dense = {n: (axes(**{f"dense{n}" if "alone" in c else "dense": n // 128}), *self.N[1:]) for n in {*self.alone} - {0}}
        self.source, self.tile, self.keyspan, self.key, self.other = axes(
            source=c["sources"], tile=len(keys), keyspan=spans, key=32, other=2
        )
        self.numbers, self.trig, self.owner = axes(number=2, piece=4), axes(trig=2, half=2), F.another_card("owner")

        self.triangle, self.queries = F.map(self.tile, (span, self.keyspan), queries * spans + keys), F.map(
            self.tile, span, queries
        )
        self.later = F.public(self.tile, (queries == keys) * 1) * F.public(
            (pos, self.key), np.triu(np.ones((32, 32), int), 1)
        )
        self.rotation = F.public((self.trig[0], self.C[3], self.other), [1, 0, 0, 1, 0, -1, 1, 0])
        self.layout = (
            Layout(F, self.T, c["positions"] // 32, c.get("nested", False))
            if c.get("packed") or c.get("rows")
            else None
        )
        self.listed = self.layout.listed if self.layout else {}
        if self.layout:
            self.later += self.layout.foreign(self.triangle)
        self.sites.tight = c.get("tight", self.tight * (c["positions"] > 7168))
        self.prefix, self.safeguard, self.hashed = "", None, c.get("hashed", HASHED).split()
        self.sooner = []  # weights whose upload has been arranged
        self.due, self.spent = [
            [],
            [],
            [],
        ], set()  # the tables and weights that the next ticks close; weights that no more rules read

    def describe(self):
        self.F.program.header["model"] = f"exact bf16, framed as {self.shape}" + rules(self.F, "exact")

    # Tables and ticks

    def after(self, readers):
        """How many ticks something must wait that these tables read. A prescribed table's copy ticks one later than itself."""
        return max(
            (1 + self.after(self.readers[name]) for name in readers.split() if name not in self.hashed), default=0
        )

    def table(self, name, kinds, features, rows=None, **more):
        t = self.sites.table(
            self.prefix + name,
            kinds,
            rows or self.T,
            features,
            hashed=name in self.hashed,
            **{"slots": int(len(kinds) == 1 and entry(*kinds).width <= 192)} | more,
        )
        self.due[self.after(self.readers[name])] += [t] * (name != "x")  # That belongs to the next layer.
        return t.sites

    def words(self, name, kind, readers, features=()):
        w = self.sites.words(self.prefix + name, self.format.WORDS[kind], self.T, features)
        self.due[self.after(readers)].append(w.table)
        return w

    def sums(self, name, features):
        return Sums(self.F, self.prefix + name, (self.T, features), "bare_sums")

    def stored(self, site, S, heads=()):
        """The bf16 numbers nearest to S."""
        site.equals(S)
        a = self.F.stored(site.name, site.value, site.axes, "bf16")
        a.carried, a.closing = True, [site.table]
        a.features, a.rows = a.axes[len(self.T) :], flat((self.T, heads))
        return a

    def tick(self, *more):
        due, self.due = [*self.due[0], *more], [*self.due[1:], []]
        weights = [w for x in due if isinstance(x, dict) for w in x.values()]
        self.spent.update(weights)
        done = dict.fromkeys(w.commitment for w in weights if self.spent.issuperset(w.commitment.values()))
        self.F.lasting = {x for x in (*self.F.tables, *self.F.commitments) if not x.name.startswith("layer")}
        with self.F.tag("tick"):
            self.F.tick(*(x for x in due if isinstance(x, Table)), open=list(done))

    # The steps of a layer

    def norm(self, name, x, w, readers, numbers=None, group=()):
        F, t, numbers = (
            self.F,
            self.words("norm" + name, "norm", readers, group),
            numbers or self.word("numbers" + name),
        )
        factor = self.factor(name, t, numbers, (x * x).sum(x.features[bool(group) :]), group)
        F.call(
            "scan_norm" if group else "exact_norm",
            {},
            {"in": x, "numbers": numbers},
            {"factor": factor, "words": t.table},
        )
        return Normed(x, w["gain" + name], t, {"in": x, "gain": w["gain" + name], "factor": factor})

    def factor(self, name, t, numbers, squares, group=()):
        """It is the largest number of NORM_BITS bits whose square, times the total, is at most the width."""
        F = self.F
        width, epsilon = (numbers.at({self.numbers[0]: i}).sum(self.numbers[1]) for i in range(2))
        least, width = 2 ** (NORM_BITS - 1), width * two(-2 * (GRID + NORM_GRID))
        F.exact(t.total * two(2 * GRID) - squares - epsilon)
        F.exact(t.step * t.costep - two(32 * WORDS["norm"]["step"] - 1))
        F.exact(t.mantissa + t.spare + 1 - least)
        F.exact(t.factor - (t.mantissa + least) * t.step)
        F.exact(t.low - t.factor * t.factor)
        F.exact(t.high - t.low - (2 * t.factor + t.step) * t.step)
        F.exact(width - t.low * t.total - t.under)
        F.exact(t.high * t.total - width - t.over - 1)
        return F.buffer(f"{self.prefix}factor{name}", "list", (self.T, group))

    def turn(self, word):
        turn = (word * self.rotation).sum(self.trig)
        if (spans := self.config["positions"] // 32) < (span := word.axes[0]).size:
            own, any = axes(span=spans, any=span.size)
            turn = (turn.at({span: any}) * self.F.map(own, any, np.arange(spans))).sum(any)
        return self.layout.by_position(turn) if self.layout else turn

    def qkv(self, n, w):
        F, C, heads = self.F, self.C, {"q": self.H, "k": self.source}
        *sites, value = self.table("q", ["turned"], (self.H, C)) + self.table(
            "kv", ["turned", "value"], (self.source, C)
        )
        sums = {name: self.sums(name + "_sums", (heads[name], C)) for name in "qk"}
        v = self.stored(value, (n.tensor * w["v"]).sum(self.D), self.source)
        F.call(
            "exact_qkv",
            {},
            n.reads | {name: w[name] for name in "qkv"},
            {name + "_sums": sums[name].buffers["distances"] for name in "qk"} | value.roles("v_") | {"v_out": v},
        )
        for name, site in zip("qk", sites):
            reads = {"sums": sums[name].buffers["distances"], "turn": self.word("turn_" + name)} | self.listed
            turn = self.turn(reads["turn"])
            plain = sums[name].equals((n.tensor * w[name]).sum(self.D)).at({C[3]: self.other})
            yield (out := self.stored(site, (turn * plain).sum(self.other), heads[name]))
            F.call("exact_turn", {}, reads, {"out": out} | (site.roles() if site.table.hashed else {}))
            site.table.calls = [("exact_turn", {}, reads, site.roles())] * (
                not site.table.hashed
            )  # Until its tick only the sums wait.
        yield v

    def attention(self, q, k, v):
        F, (_, slot, span, pos), H, tile, keyspan, key = self.F, self.T, self.H, self.tile, self.keyspan, self.key
        keys, values = ((self.word("sources") * a).sum(self.source).at({span: keyspan, pos: key}) for a in (k, v))
        t, [score] = self.words("query", "query", "scores", H), self.table(
            "scores", ["score"], (H, key), (slot, tile, pos), chunk=(slot, H[:2])
        )
        [mixed] = self.table("o", ["mixed"], (H, self.C))

        idle = self.config.get("idle")
        awake = self.word("awake") if idle else 1  # An idle head sees no key.
        reference = (
            (self.queries * (t.reference - awake * 2**REFERENCE)).sum(span) * 8 * (1 - self.later)
        )  # So a tiny masked score stays short.
        score.equals(reference - (self.triangle * q * keys).sum(span, keyspan, self.C) * two(SCORE_UNIT))
        score.table.exact_rules.append(score.masked - 1 + awake * (1 - self.later) if idle else score.masked - self.later)
        F.exact((self.queries * score.highest).sum(tile, key) - awake - t.others)

        score.value.features, score.value.rows, score.value.at_once = (slot, keyspan, *H, key), (), True
        weights, one = self.triangle * score.value * t.factor * two(MEAN_GRID), two(-MEAN_GRID - WEIGHT_GRID)
        F.exact(
            weights.sum(tile, keyspan, key) * one + t.under - awake * one
        )  # The word under is less than one, so the factor isn't 0.
        F.exact(t.factor * (t.under + t.over + 1) + t.under - awake * one)
        o = self.stored(mixed, (weights * values).sum(tile, keyspan, key))
        self.word("sources").where = (self.source,), F.buffer("picks", "list", H)
        F.call(
            "exact_attend",
            {},
            {"q": q, "k": k, "v": v, "sources": self.word("sources")} | self.listed | ({"awake": awake} if idle else {}),
            score.roles("score_")
            | mixed.roles()
            | {"words": t.table, "out": o, "picks": self.word("sources").where[1]},
        )
        return o

    def add(self, name, x, update, reads):
        [site] = self.table(name, ["long_stream" if "choice" in reads else "stream"], self.D)
        out = self.stored(site, x + update)
        self.F.call("exact_add", {}, reads | {"stream": x}, site.roles() | {"out": out})
        return out

    def route(self, n, w):
        """Returns the routed input, the one-hot of the expert, and the pass's lists."""
        F, E, (starts, shares) = self.F, self.E, zip(*sigmoid_steps())
        seats = axes(seat1=-(-size(E) // 128), seat2=4, seat3=32)
        t, [gap] = (
            self.words("route", "route", "routed_neurons"),
            self.sites.table(self.prefix + "gaps", ["margin"], self.T, seats, hashed=True).sites,
        )
        self.due[0].append(gap.table)
        self.due[self.after("routed_neurons")].append(
            chosen := F.table(self.prefix + "chosen", self.T[1:3], E, self.T[3], {"on": 1}, hashed=True)
        )
        self.sites.unhashed.append(chosen)
        best = t.best * two(NORMED_GRID) - 2**LIFT
        gap.equals((F.map(E, seats, range(size(E))) * (best - (n.tensor * w["router"]).sum(self.D))).sum(E))
        F.exact(
            self.sites.number(gap.forms["zero"], seats) - t.first * (1 + 2 * t.ties)
        )  # So the chosen gap is the first that is 0.
        F.exact(self.sites.number(chosen.on, E) - t.first)
        F.exact(chosen.on.sum(E) - 1)

        lifted = best + self.word("dense").at({self.numbers: 0}) * 2**LIFT
        F.exact(t.pick("step", [1] * len(starts)) - 1)
        F.exact(lifted - t.pick("step", starts) * two(GRID) - t.under * two(NORMED_GRID))
        F.exact(t.pick("step", [*starts[1:], -2 * starts[0]]) * two(GRID) - lifted - (t.over + 1) * two(NORMED_GRID))
        F.exact(t.sigmoid - t.pick("step", shares))
        F.exact(t.share - t.sigmoid * n.words.factor)

        lists = {name: F.buffer(self.prefix + name, "list", self.T) for name in ("choice", "share")}
        F.call(
            "exact_route",
            {},
            n.reads | {"router": w["router"], "dense": self.word("dense")},
            lists | gap.roles("gap_") | {"words": t.table},
        )
        F.call(
            "ends_onehot",
            {"divisor": 1, "size": size(E)},
            {"tokens": lists["choice"]},
            {"table": chosen, "list": (where := F.buffer("chosen", "list", self.T))},
        )
        return n.x * t.share * n.gain * two(GRID + NORM_GRID), chosen.on.hot(E, where).at({E[0]: self.owner}), lists

    def neurons(self, part, n, w, N):
        """Returns the roles that the pass writes. Routed sums are kept, so that the copies' rules needn't go through each expert."""
        (gate, neuron), ups = self.table(part + "neurons", [part + "gate", part + "neuron"], N), self.sums(
            part + "ups", N
        )
        G, U = ((n * w[part + name]).sum(self.D, (self.owner, self.E[1]) if part else ()) for name in ("gate", "up"))
        gate.equals(gate.part("sum", G) if part else G)
        h = self.stored(neuron, gate.value * ups.equals(U, kept=bool(part)))
        return (
            gate.roles(part + "gate_")
            | neuron.roles(part)
            | {part + "up_sums": ups.buffers["distances"], part + "out": h}
        )

    def mlp(self, x, w, mlp):
        return self.add("x", x, *self.gated(self.norm("2", x, w, self.readers["middle"]), w, mlp))

    def gated(self, n, w, mlp):
        """Returns the update, and what the pass reads for it."""
        F, N, parts, lists = self.F, mlp["gate"].rows, [("", n.tensor, 1)], {}
        if "router" in w:
            share, hot, lists = self.route(n, w)
            N, parts = self.N, parts + [("routed_", share, hot)]
        writes, reads, update = {}, {role: lists[role] for role in lists.keys() & {"choice"}}, 0
        for part, given, hot in parts:
            writes |= self.neurons(part, given * hot, mlp, N)
            reads |= {part + "in": (h := writes[part + "out"]), part + "weights": (down := mlp[part + "down"])}
            update += (h * hot * down).sum([a for a in down.axes if a not in self.D])
        F.wait(early := {key: mlp[key] for key in mlp if "down" not in key})
        F.call("exact_neurons", {}, n.reads | early | lists, writes)
        F.wait(*(mlp[key] for key in mlp if key not in early))
        return update, reads

    def probe(self, n):
        if self.safeguard:
            self.due[max(self.after("q kv") - 1, 0)] += self.safeguard.probe(n)[
                1
            ]  # Its rule then joins beside those of q, k and v.

    def layer(self, x, w, mlp):
        self.F.wait(w)
        with self.F.tag("attention"):
            self.probe(n := self.norm("1", x, w, self.readers["x"]))
            o = self.attention(*self.qkv(n, w))
            middle = self.add("middle", x, (o * w["o"]).sum(self.H, self.C), {"in": o, "weights": w["o"]})
        self.due[self.after(self.readers["x"])] += x.closing
        for key, weight in (w | mlp).items():
            self.due[self.wait(key)].append({key: weight})
        with self.F.tag("mlp"):
            return self.mlp(middle, w, mlp)

    # Weights

    def shapes(self, layer):
        """Rows and columns of a layer's two sets of weights."""
        D, N, heads, sources = (
            self.D,
            self.dense.get(self.alone[layer], self.N),
            (self.H, self.C),
            (self.source, self.C),
        )
        rest = {
            "gain1": self.split(D),
            "gain2": self.split(D),
            "q": (heads, D),
            "k": (sources, D),
            "v": (sources, D),
            "o": (D, heads),
        }
        mlp = {"gate": (N, D), "up": (N, D), "down": (D, N)}
        if layer in self.routed:
            rest["router"] = self.E, D
            mlp |= {
                "routed_" + name: ((self.owner, self.E[1], inputs), outputs) for name, (outputs, inputs) in mlp.items()
            }
        return {"rest": rest, "mlp": mlp}

    def split(self, on):
        """A small tensor has as few rows as the cards can share."""
        on = flat(on)
        return next((on[:k], on[k:]) for k in range(1, len(on) + 1) if size(on[:k]) % self.F.card.size == 0)

    def declare(self, name, shapes):
        return self.F.weights(name, {key: (*shape, "bf16") for key, shape in shapes.items()})

    def wait(self, key):
        return (
            0
            if "down" in key
            else self.after("routed_neurons") if "routed_" in key else 1 if key in ("gate", "up") else 2
        )

    def tree_of(self, layer, key):
        """The experts' gate and up have a tree of their own. All other weights close beside some experts' down."""
        if self.config.get("everywhere"):
            return layer + self.wait(key)
        return layer + 1 if key in ("routed_gate", "routed_up") else layer + self.wait(key) | 1

    @cache
    def tree(self, number):
        return self.declare(
            f"tree{number}",
            {
                f"layer{layer}/{kind}/{key}": shape
                for layer in range(self.config["layers"])
                for kind, shapes in self.shapes(layer).items()
                for key, shape in shapes.items()
                if self.tree_of(layer, key) == number
            },
        )

    @cache
    def weights(self, layer):
        """Starts their upload."""
        rest, mlp = (
            {key: self.tree(self.tree_of(layer, key))[f"layer{layer}/{kind}/{key}"] for key in keys}
            for kind, keys in self.shapes(layer).items()
        )
        late = dict(
            zip(
                ("routed_down", "routed_up", "routed_gate"),
                self.config.get("uploads", UPLOADS[self.sites.tight])
                * (
                    self.F.plan
                    and not self.F.program.once
                    and layer >= self.config.get("uploads_from", 1)
                    and "router" in rest
                ),
            )
        )
        self.F.fetch(
            rest,
            *(
                mlp[key]
                for key in sorted(mlp, key=lambda key: "down" in key)
                if key not in late and mlp[key] not in self.sooner
            ),
        )
        self.sites.uploads += [(late[key], mlp[key]) for key in reversed(late)]
        if (
            "gates" in self.config and late and layer + 1 in self.routed and "routed_gate" in self.shapes(layer + 1)["mlp"]
        ):  # The next experts' gate follows after so many late sum-checks.
            self.sooner.append(
                gate := self.tree(self.tree_of(layer + 1, "routed_gate"))[f"layer{layer + 1}/mlp/routed_gate"]
            )
            self.sites.uploads.append((self.config["gates"], gate))
        return rest, mlp

    def layer_words(self):
        turn = axes(span=self.config["turns"] // 32), self.T[3], self.C[:3], self.trig
        return {
            "numbers1": self.numbers,
            "numbers2": self.numbers,
            "turn_q": turn,
            "turn_k": turn,
            "sources": (self.H, self.source),
        } | ({"awake": self.H} if self.config.get("idle") else {})

    def words_of(self, layer, words):
        return words

    @cache
    def all_words(self):
        """The small words of all layers are one more commitment, which opens at the end."""
        c, layer = self.config, self.layer_words()
        words = {f"layer{i}/{key}": on for i in range(c["layers"]) for key, on in self.words_of(i, layer).items()}
        words |= {f"layer{i}/dense": self.numbers for i in self.routed if "gate" in self.shapes(i)["mlp"]}
        words |= {"last/numbers": self.numbers, "last/gain": self.D} if c["ends"] else {}
        return self.loaded(f"words{c['turns']}", {key: self.split(on) for key, on in words.items()})

    def loaded(self, name, shapes):
        self.F.fetch(w := self.declare(name, shapes))
        self.F.wait(w)
        return w

    def word(self, key):
        return self.all_words()[self.prefix + key]

    # The model

    def ends(self, kind=None):
        from functions.exact.ends import ExactEnds

        guard = self.config.get("safeguard")
        ends = (kind or ExactEnds)(
            self,
            layout=self.layout,
            safeguard=None if guard is None else guard | {"layers": self.config["layers"]},
            shut=self.shut(),
            **self.config["ends"],
        )
        self.F.lineup = (
            " ".join(
                map(
                    str,
                    ["exact", *self.shape[:7], size(ends.V[1:-3]), size(ends.V[-3:-1]), ends.told_at_once]
                    + self.fixed_turns(),
                )
            )
            + "\n"
        )
        return ends

    def shut(self):
        """The row that no request may use."""

    def by_layer(self):
        return {"alone": self.config.get("alone", [])}

    def fixed_turns(self, still=True):
        """The menu of turns, strict, pins and the layers' kinds, for the line-up."""
        parts = ["strict", *(int(strict(self.F, x)) for x in STRICT)] * bool(fixes(self.F, "strict"))
        parts += pin_words(self.F, self.config)
        parts += [x for word, own in self.by_layer().items() if any(own) or word == "sees" and own for x in (word, len(own), *own)]
        if not has_menu(self.F):
            return parts
        given = self.F.engine.settings.fixes
        return turns.named(given, self.config["turns"], HEAD // 2, 2**-SCORE_UNIT, still) + parts

    def start(self, ends):
        if ends:
            x, w, self.safeguard = ends.embed(), ends.embedding, ends.safeguard
        else:
            w = self.loaded(f"input{size(self.T)}", {"x": (self.T, self.D)})
            x = self.F.stored("first", w["x"], (self.T, self.D), "bf16")
            self.F.program.copy(x.array, w["x"].array)
        x.features, x.rows, x.closing = self.D, self.T, [w]
        return x

    def run(self):
        F, layers, ends = self.F, self.config["layers"], self.config["ends"] and self.ends()
        self.all_words()
        x = self.start(ends)
        for layer in range(layers):
            self.prefix = f"layer{layer}/"
            with F.tag(f"layer{layer}"):
                w, *_ = map(self.weights, range(layer, min(layer + 2, layers)))
                if ends and layer == layers - 1:
                    F.fetch(ends.head)
                x = self.layer(x, *w)
                self.tick()
        self.prefix = "last/"
        with F.tag("last"):
            if ends:
                layers or F.fetch(ends.head)
                self.probe(n := self.norm("", x, {"gain": self.word("gain")}, ""))
                self.due[0].remove(n.words.table)
                ends.judge(n, self.tick)
            else:
                self.tick()
        for table in (
            table
            for line in F.program.lines
            if self.sites.tight and line.op == "lanes"
            for table in line.fields["tables"]
        ):
            table |= {"twice": True} if lanes_bytes({"tables": [table]}) > 2e9 / self.sites.tight else {}
        return F  # Its finish() takes the hashed tables that are left.


def settings(words):
    return {key: json.loads(value) for key, value in (word.split("=", 1) for word in words if "=" in word)}


def planner(config, size="25MB", kind=Exact, small=TOY):
    if config.get("long") and kind is Exact:
        return extra("functions.far.tokens").short(config, size)
    config, engine = dict(config), equation.priced(SIZES[size], config.get("packed"))
    if toy := config.pop("toy", False):
        config, engine = config | small, engine | equation.TOY | {"weight_tails": 256}
        engine |= {"weight_cosets": 1} if config.get("engine", {}).get("moves") else {}
    engine |= config.pop("engine", {})
    if shape := config.pop("shape", None):
        engine |= {"rarer": 1} if shape["layers"] > config["layers"] and not toy else {}  # More layers have more errors.
        ends = config["ends"] | shape["ends"]
        ends["at_once"] *= 1 if toy or "piece" in ends else WIDE["ends"]["lines"] // ends["lines"]
        config |= shape | {"ends": ends} | ({"toy_layers": shape["layers"]} if toy else {})
        if not toy and (most := engine["weight_running"]) >= SIZES[size]["weight_running"]:
            d, n = config["width"], config["neurons"]
            whole = 0 in alone(config) and not (d % 1024 and n % 1024)
            engine |= codes.sized(4 * (sum(weights(config)) + 2 * ends["lines"] * d), whole * 4 * config["experts"] * n * d, max(most, 2**30))
    if not toy and config["slots"] * config["positions"] % 512 and (config["heads"] % 8 or "pool" in config):
        engine |= {"densest": 32}  # Copies divide among the cards.
    return kind(config, toy=toy, **engine)


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[3:]), *SIZES.keys() & sys.argv).run()
    F.finish(sys.argv[1], setup=sys.argv[2])
    print(F.report())
