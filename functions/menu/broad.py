# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The wide frame's layer (functions/ints/wide.py) as kinds of the menu, at the model's own sizes.

A layer has two halves of neurons: dense ones, and those of each chosen expert. Norms on q, k and the two outputs are kinds, and so is the router.
"""

from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ints.frame import REACH
from functions.ints.rules import Llama
from functions.ints.settings import CARRY_BITS, FACTOR_BITS, GROUP, HEAD, ONES, ROOT_BITS, bits_for, inner_code
from functions.ints.wide import FINER, NORMED, Wide, largest_factor, largest_share, usual
from functions.menu import angles
from functions.menu.folded import tiles
from functions.menu.integer import BITS, Integer
from plan.function import axes
from plan.rooms import masks_of, meet
from plan.tensors import Axis, flat, size

ANGLES = 2  # tables that a model's layers choose from
FLOOR = 34  # the bits of a norm's floor, so that its words fit a place
BITS |= {
    "inner_floor": FLOOR,
    "outer_floor": FLOOR,
    "last": 1,
    "heads_root": 8,
    "dense_root": 8,
    "head_sum": 24,
    "pick": 1,
    "still": 1,
    "q_squared": 1,
    "k_squared": 1,
    "largest": 16,
    "routed_down_line": 28,
} | {"plain_" + name: FACTOR_BITS for name in NORMED}
BITS |= {
    f"{name}_{what}": n
    for name in NORMED
    for what, n in (("eps", 90), ("target", 60), ("root", 46), ("factor", FACTOR_BITS))
}


def stepped(settings, positions):
    own = [*settings["angles"], *[[0, [0] * HEAD]] * ANGLES][:ANGLES]
    return [angles.of_rates(n, rates, positions) for n, rates in own]


def turning(c, settings, positions):
    """The tables of cosines and sines, on (table, position, parity and pair)."""
    if c.get("fixed"):
        return [*zip(*(x["table"] for x in stepped(settings, positions)))]
    tables = [*settings["angles"], *[[1, [0] * HEAD]] * ANGLES][:ANGLES]
    return [
        [np.rint(n * f(np.outer(range(positions), rates))).astype(int) for n, rates in tables] for f in (np.cos, np.sin)
    ]


class Either(tuple):
    """A factor of two terms that are live in different places."""

    def __new__(cls, *terms):
        return super().__new__(cls, terms)

    def __mul__(self, a):
        return sum(term * a for term in self)


class Broad(Wide, Integer):
    FAMILY, PREFIX = "wide", "wide/"
    PARTS = [("block", "plain", "experts")]

    def own_axes(self):
        F, spans = self.F, self.span.size
        for axis in axes(
            one_query=1,
            partner=2,
            spans_apart=self.menu.all_spans.size,
            keys_apart=64,
            leader=2,
            other_rank=self.menu.rooms["ranks"],
            angles=ANGLES,
        ):
            setattr(self, axis, axis)
        self.query, self.H = self.one_query, (self.axis("wide_head0", "heads", 4), *axes(head1=2, head2=2))
        self.others = tuple(Axis("other_" + a, a.size) for a in self.H)
        self.menu.roomy[self.others[0]] = self.menu.roomy[self.H[0]]
        self.K = *self.H, self.pair, *self.C
        self.Q, self.heads, self.E = (
            (self.query, *self.K),
            (self.query, *self.H),
            (self.axis("wide_expert", "ranked", F.card.size),),
        )
        self.groups = self.axis("wide_group", "neurons", GROUP)
        assert not self.most_experts() & self.most_experts() - 1, "the room for ranked experts is a power of two"
        queries, keys, spare = tiles(spans)
        self.distance = F.map(self.tile, self.spans_apart, (queries - keys).clip(0)) * F.public(self.tile, 1 - spare)
        self.distance *= F.map((self.pos, self.key), self.keys_apart, 32 + np.subtract.outer(range(32), range(32)))
        self.besides = {}, {}, {}
        self.rotary = turning(self.menu.settings, self.settings, self.menu.longest)
        on = self.angles, self.menu.all_spans, self.pos, self.H[-1], self.C
        self.tables_of_angles = [self.fitted(name, np.array(x), on) for name, x in zip(("cos", "sin"), self.rotary)]
        self.longest_turns = self.fitted(
            "root", [isqrt(max(int((c**2 + s**2).max()), 1) - 1) + 1 for c, s in zip(*self.rotary)], self.angles
        )
        if self.menu.settings.get("fixed"):
            self.steps = angles.words(self, stepped(self.settings, self.menu.longest), self.angles, on[-2:])
        inner = self.D[1:-1]
        self.last = self.fitted(
            "last", 1 * (np.arange(self.D[0].size) == int(self.D[0].size) - 1), self.D[0]
        ) * F.public(inner, 1 * (np.arange(size(inner)) == size(inner) - 1))

    def switches(self, layer):
        more = layer and layer["more"]
        norms = {name: bool(layer) and "weights" in more["norms"][name] for name in "qk"}
        return Integer.switches(layer) | norms | {name: bool(layer and more["second"][name]) for name in ("o", "down")}

    def layer(self, i, own):
        views = self.kinds(f"layer{i}", self.switches(own))
        if block := views["block"]:
            for m in (
                views[name] for name in NORMED if views[name] and not self.is_open
            ):  # So a sum of its terms and the block's is off with the block.
                self.F.part_of |= {x: y for x in masks_of(m.unit) for y in masks_of(block.unit)}
                m.slot = m.slot.sized(meet(m.slot.size, block.slot.size))
                m.T = (self.F.card, m.slot, *self.position)
                m.token = m.T[1:]
            chosen = self.axis(
                "wide_rank", "ranks", 1, f"layer{i}/wide/chosen", own["more"]["chosen"] if own and own["router"] else 0
            )
            dense = self.in_parts(
                "wide_dense",
                "dense",
                GROUP,
                f"layer{i}/wide/dense",
                GROUP * len(own["halves"][0]["groups"]) if own else 0,
            )
            layer = own if self.is_open else self.settings["layers"][0]
            for m in filter(None, views.values()):
                m.views, m.own, m.ending, m.more = views, layer, 0, usual(self.shape) | layer.get("more", {})
                m.plain, m.routed, m.chosen, m.rank = views["plain"], views["experts"], chosen, self.menu.full(chosen)
                m.dense, m.routed_neurons = (*dense, *self.within), (chosen, self.groups, *self.within)
        return block

    def declared(self):
        inputs, N, own = self.feature_axes(inner_code(self.own)), self.routed_neurons[1:], (self.owner, self.E)
        yield self, {
            "q": (self.Q, self.wide),
            "k": (self.K, self.wide),
            "v": (self.K, self.wide),
            "first_k": self.K,
            "first_v": self.K,
            "o": (self.D, self.Q),
        }
        yield self, {"gate": (self.dense, inputs), "up": (self.dense, inputs), "down": (self.D, self.dense)}
        for name, on in ("o", self.Q), ("down", self.dense):
            if m := self.views.get(name):
                yield m, {"second_" + name: (self.D, on)}
        if self.routed:
            yield self.routed, {
                "router": (self.share, self.E, self.D),
                "routed_gate": (own, N, inputs),
                "routed_up": (own, N, inputs),
                "routed_down": (own, self.D, N),
            }

    def needs_entries(self):
        yield self, (self.D[0], self.H[0], *self.dense[: 1 + ("columns" in self.menu.settings)])
        yield self.routed, (self.E[0], self.groups, self.chosen)

    def fitted(self, name, data, on=()):
        """All ranks have the same words."""
        if name.startswith("routed_") and on and flat(on)[0] == self.chosen:
            data, on = data and data[: len(data) // max(int(self.chosen.size), 1)], flat(on)[1:]
        return super().fitted(name, data, on)

    def call(self, name, args, reads, writes):
        more, self.besides = self.besides, ({}, {}, {})
        for m in filter(None, getattr(self, "views", {}).values()):
            m.besides = self.besides
        Integer.call(self, name, *(x | own for x, own in zip((args, reads, writes), more)))
        for role in (role for role in {**writes, **more[2]} if role.endswith("features")):
            self.lay_ones({**writes, **more[2]}[role], self.routed if role.startswith("routed") else self)

    # The constant channels

    def ones(self, code):
        return code.encode(np.array([ONES])).tolist()

    def with_constants(self, code, forms):
        byte = self.feature_axes(code)[0]
        return forms - self.last * forms + self.F.public(byte, self.ones(code)) * self.last

    def features(self, name, code, bits):
        return self.stored(name, self.with_constants(code, self.feature_forms(code, bits)), self.feature_axes(code), 1)

    def forms(self, code):
        x, features = super().forms(code)
        return x, self.with_constants(self.code, features)

    def lay_ones(self, features, m):
        code = inner_code(self.own) if features.name.endswith(("inner/features", "routed/features")) else self.code
        self.F.call("ints_ones", {"ones": self.ones(code), "slots": m.slot.size}, {"out": features}, {"out": features})

    def from_planes(self, features, code, bits):
        unpack = super().from_planes(features, code, bits).unpack
        features.unpack = lambda: (
            unpack(),
            self.F.program.call(
                "ints_ones", {"ones": self.ones(code)}, {"out": features.array}, {"out": features.array}
            ),
        )
        features.further = 1
        return features

    def head_form(self, n):
        return n - self.last * (n - 2 * ONES)

    def head_input(self, stream, into):
        self.call("head_input", {"ones": 2 * ONES}, {"x": stream.x}, {"out": into})

    # The further norms

    def block(self, stream, w, into):
        self.norms = {}
        super().block(stream, w, into)

    def outer_norm(self, V, *args, **options):
        stream = Integer.outer_norm(self, V, *args, **options)
        for m, name, roots, squares in getattr(self, "norms", {}).values():
            self.F.rule(
                roots.root * roots.root
                + roots.left
                - squares
                - m.fitted(name + "_eps", self.more["norms"][name]["eps"]),
                by=stream.table,
            )
        self.F.settle(*getattr(self, "seconds", {}).values())
        return stream

    def factor(self, name, squares, on, plain):
        """The kind's row words, which divide by the root of these squares. Without the kind it is 'plain'."""
        m, norm, n = self.views[name], self.more["norms"][name], ROOT_BITS
        assert (
            largest_factor(norm) < 1 << FACTOR_BITS and norm["target"] < 1 << 60
        ), f"{self.name}: the factor of {name} could leave its planes"
        self.also({f"{name}_norm": norm})
        if not m:
            return plain
        roots = m.table(f"{name}/roots", on, {"root": n, "left": n + 1, "spare": n + 1}, words=True)
        t = m.table(f"{name}/factors", on, {"m": FACTOR_BITS, "rest": n, "room": n}, words=True)
        self.F.rule(roots.left + roots.spare - 2 * roots.root)
        self.floor_rules(t, m.fitted(name + "_target", norm["target"]), roots.root + 1)
        found = self.F.buffer(f"{self.name}/{name}/roots", "int", (m.T, on, self.two), digits=7)
        self.also(writes={f"{name}_roots": found})
        self.norms[name] = m, name, roots, squares(m)
        self.laid[name] = found, roots, t
        return t.m if self.is_open else Either(t.m, plain)

    def head_factor(self, name, sums, reach):
        norm, number = self.more["norms"][name], np.arange(size(self.heads)) // self.more["together"]
        self.F.known(sums, 1 << BITS["head_sum"])  # by the caps on lines
        sums.gathers = True
        listed, entries = norm.get("weights", [0] * size(self.Q)), self.K[len(self.H) :]

        def squares(m):
            own, across = m.local(sums), dict(zip(self.H, self.others))
            each = (m.fitted(name + "_weights", listed, self.K) * own * own).sum(entries, *own.axes[4 : -len(self.K)])
            return (
                m.fitted(name + "_together", 1 * (number[:, None] == number), (self.H, self.others)) * each.at(across)
            ).sum(self.others)

        most = [
            (norm["target"] << FINER) // isqrt(x << 2 * FINER) if x else largest_factor(norm) * (min(reach, self.head_sum()) if "cap" in self.more else reach)
            for x in np.reshape(listed, (-1, HEAD)).min(1)
        ]
        return self.factor(
            name, squares, self.H, self.fitted("plain_" + name, norm["target"] * ("weights" not in norm))
        ), np.array(most, object).reshape(-1, size(self.H), 1)

    def output_factor(self, name, inputs, w, on, digits):
        if m := self.views.get(name):
            self.seconds[name] = y = m.stored(
                f"second_{name}/sums", (m.local(inputs) * w["second_" + name]).sum(on), self.D, digits
            )
            self.also(
                reads={"second" if name == "o" else "second_down": w["second_" + name]}, writes={"second_sums": y}
            )
        plain = self.fitted(
            "plain_" + name, self.more["norms"][name]["target"] * (not self.more.get("second", {}).get(name))
        )
        return self.factor(name, lambda m: (y * y).sum(self.D), (), plain)

    def lay_norms(self):
        for name, (found, roots, t) in self.laid.items():
            Integer.call(
                self.views[name],
                "norm_words",
                {"target": self.more["norms"][name]["target"], "which": name},
                {"found": found},
                {"roots": roots, "factors": t},
            )

    # Attention

    def project(self, stream, w, layer):
        more, self.seconds, self.laid = self.more, {}, {}
        pick = self.fitted("pick", 1 * (np.arange(ANGLES) == more.get("angles", -1)), self.angles)
        cos, sin = ((pick * self.menu.in_slot(x)).sum(self.angles) for x in self.tables_of_angles)
        self.picked = pick, self.fitted("still", int(more.get("angles", -1) < 0))
        self.turn = cos + self.picked[1], sin
        self.cos, self.sin = (
            (x[more["angles"]] for x in self.rotary)
            if more.get("angles", -1) >= 0
            else (np.ones(1, int), np.zeros(1, int))
        )
        self.also({"together": more["together"], "angles": more.get("angles", -1)})
        heads = Llama.project(self, stream, w, layer)
        heads.bound <<= more["joined"]
        beyond = self.menu.longest - more["window"] if 0 < more["window"] < self.menu.longest else 0
        lost = 2 * heads.bound + (2 << layer["exp"]["low"])
        if self.menu.settings.get("fixed") and (most := self.menu.settings["wide"]["limits"].get("score")):
            lost = angles.loss(most, layer["exp"]["low"])
            assert not beyond or more["window"] >= min(self.menu.settings["fixed"], self.menu.longest), "the window is too short for the class"
        more["far"] = ([0] * more["window"] + [lost] * beyond) * (beyond > 0)
        heads.bound += max(more["far"], default=0)
        return heads

    def rotate(self, y):
        return Llama.rotate(self, y)

    def output(self, stream, o, w, layer):
        factor = self.output_factor("o", o.value, w, self.Q, 5)
        V = self.stored("middle", stream.carry * stream.x + factor * (o.value * w["o"]).sum(self.Q), self.D, 6)
        reads = {"carry": stream.carry, "x": stream.x, "o": o.lowered, "wo": w["o"]}
        self.call("output", {"bits": bits_for(self.weight_size(w["o"]))}, reads, {"out": V})
        return V, SimpleNamespace(length=None)

    # The router

    def most_experts(self):
        return self.menu.rooms["ranked"]

    def logits(self, sums, bound):
        return Wide.logits(self, sums, self.bound("logit", bound))

    def choose(self, logits, best, bound):
        E, most = (self.share, *self.E), self.most_experts()
        choice = self.table("choice", (), {"expert": bits_for(most - 1)}, words=True)
        self.gaps = most * (best - logits) + self.count(E) - choice.expert, bits_for(most * (2 * bound + 1))
        return {"choice": choice}, None

    def route(self, t, w, layer, made):
        Llama.route(self, t, w, layer, made)
        made.args["room"] = self.most_experts()

    def table(self, name, on, fields, *args, **options):
        if name.endswith("/length"):
            fields = fields | {"short": FLOOR, "past": self.limit(f"{name}/root", fields["root"])}
        if name != "ranks":
            return Integer.table(self, name, on, fields, *args, **options)
        shares = {key: fields.pop(key) for key in ("m", "rest", "room")}
        parts = [
            Integer.table(self, own, on, x, *args, **options) for own, x in (("ranks", fields), ("shares", shares))
        ]
        return SimpleNamespace(
            parts=parts, **{key: getattr(t, key) for t, x in zip(parts, (fields, shares)) for key in x}
        )

    def inner_norm(self, V, length, w, layer):
        inner = Integer.inner_norm(self, V, length, w, layer)
        if m := self.routed:
            m.rank_experts(inner, layer)
        return inner

    def rank_experts(self, inner, layer):
        F, menu, E = self.F, self.menu, self.E[0]
        picks, picked = self.hot_table("picks", self.rank, (self.share, menu.full(E)))
        F.rule(menu.narrowed(picks.on, E).sum(self.share, E) - 1)
        picked = menu.narrowed(picked, E)
        inner.lines, ranks, near = self.ranks(inner, picked, layer)
        inner.shares = self.stored("wide/shares", menu.narrowed(ranks.m, self.chosen), self.chosen, 3)
        inner.hot, inner.addresses = menu.narrowed(picked, self.chosen).at({self.share: self.owner}), F.buffer(
            f"{self.name}/addresses", "list", (self.T, self.chosen)
        )
        args = {key: self.more[key] for key in ("bonus", "lift", "by_sigmoid", "chosen", "mix", "total", "near")} | {
            "room": self.most_experts()
        }
        self.call(
            "ranks",
            args,
            {"logits": self.levels},
            {
                "lines": inner.lines,
                "ranks": ranks.parts[0],
                "shares_words": ranks.parts[1],
                "near": near,
                "shares": inner.shares,
                "addresses": inner.addresses,
            },
        )

    # Neurons

    def neurons(self, before, bound, inner, w, layer):
        reads, writes, tables, halves = {"before": before}, {}, [], []
        V = self.fitted("keep", layer["keep"]) * before
        if "o" in self.seconds:
            V += self.views["o"].fitted("aside", self.more["aside"]) * self.seconds["o"]
            reads["aside"] = self.seconds["o"]
        for half, (name, m, N) in zip(layer["halves"], self.halves(layer), strict=True):
            half = half | {key: half[key] * (int(self.chosen.size) if name else 1) for key in ("groups", "counts")}
            features, over = getattr(inner, name + "features"), (self.owner, self.E) * bool(name)
            gate, up = (
                ((inner.hot if name else 1) * features * w[name + key]).sum(over, features.axes[len(self.T) :])
                for key in ("gate", "up")
            )
            if name:
                gate = writes["routed_gate_sums"] = m.stored("routed_gate_sums", gate, N, 3)
            made = m.activation(name, gate, up, N, half)[0]
            self.F.known(
                made["h"], ((REACH[0] * REACH[1] + REACH[2]) * self.largest_sum() >> half["shift"]) + 1
            )  # by silu_room
            counted = m.fitted(name + "loudness", half["counts"], N[:2]) * made["h"]
            if name:
                V += (inner.shares * inner.hot * counted * w["routed_down"]).sum(over, N)
                reads |= {"addresses": inner.addresses, "shares": inner.shares}
            else:
                V += self.output_factor("down", made["h"], w, N, 6) * (counted * w["down"]).sum(N)
            reads |= {name + key: w[name + key] for key in ("gate", "up", "down")} | {name + "features": features}
            writes |= {name + role: x for role, x in made.items()}
            tables.append(made["table"])
            halves.append(half)
        V = writes["out"] = self.stored("end", V, self.D, 7)
        self.call("neurons", {"keep": layer["keep"], "halves": halves, "aside": self.more["aside"]}, reads, writes)
        self.lay_norms()
        for t in tables:
            t.long_ticks = True
        if self.is_open:
            self.leave_bounds(layer)
        return V, SimpleNamespace(length=None)

    def head_sum(self):
        own = isqrt(self.more["cap"] * self.often(0)) + 1 if "cap" in self.more else 2**24
        return max(min(super().head_sum(), own), 2**22)  # The first token's k is a weight.

    def largest_sum(self):
        """The constant channels are no longer than a norm's output."""
        return 2 * self.sum

    def leave_bounds(self, layer):
        """Words that only the one-time proof reads (ranges.py)."""
        more, root = self.more, lambda x: isqrt(x - 1) + 1 if x else 0
        turn, width = root(int((self.cos**2 + self.sin**2).max())), self.shape["width"]
        for name, code, norm, ones in ("cap", self.code, self.settings["start"], 0), (
            "inner_cap",
            inner_code(layer),
            layer["inner"],
            ONES,
        ):
            self.fitted(name, min(most := code.cap(norm, width, self.sum, ones), more.get(name, most)))
        self.fitted("often", self.often(0))
        for name, norm in more["norms"].items():
            self.fitted(name + "_root", isqrt(norm["eps"]))
            self.fitted(name + "_factor", largest_factor(norm))
        for name in "qk":
            norm, scale = more["norms"][name], np.repeat(
                np.reshape(layer[name]["scale"], (-1, 1, HEAD // 2)).astype(object), 2, 1
            )
            least = np.reshape(
                [isqrt(x << 2 * FINER) for x in norm.get("weights", [0] * size(self.Q))], scale.shape
            ).astype(object)
            normed = least.min((1, 2)) > 0  # A spare head has no weights, scales or lines.
            over = lambda x: (-(-x * norm["target"] // np.maximum(least, 1))).max((1, 2))
            reach = np.where(normed, over(scale), layer[name]["reach"])
            self.fitted(name + "_least", least.ravel().tolist(), self.K)
            self.fitted(name + "_squared", (1 * normed).tolist(), self.H)
            self.fitted(
                name + "_most",
                np.where(normed, over(1 << FINER), (self.head_sum() << FINER) * scale.any((1, 2))).tolist(),
                self.H,
            )
            self.fitted(name + "_reach", reach.tolist(), self.H)
            self.fitted(
                name + "_length", [(x * turn >> layer[name]["shift"] - FINER) + isqrt(HEAD) for x in reach], self.H
            )
        loudest = {}
        for half, (name, m, N) in zip(layer["halves"], self.halves(layer)):
            curve = self.leave_curve(name, half, on := N[bool(name) : 2])
            peaks = [(x * self.sum >> half["shift"]) + 1 for x in curve]
            self.fitted(name + "peaks", peaks, on)
            loudest[name] = root(
                GROUP * sum((n * x) ** 2 for n, x in zip(half["counts"] if name else [1] * len(peaks), peaks))
            )
        lines, wide, o = more["lines"], self.length(1), root(size(self.Q)) * self.peak
        largest = [largest_share(more, r) * (r < more["chosen"]) for r in range(self.rank.size)]
        before = self.settings["start"] if self.name == "layer0" else layer["outer"]
        middle = ((before["target"] >> before["shift"] - 1) + wide << CARRY_BITS) + wide * largest_factor(
            more["norms"]["o"]
        ) * lines["o"] * o
        update = (
            more["aside"] * lines["second_o"] * o + largest_factor(more["norms"]["down"]) * lines["down"] * loudest[""]
        )
        self.ending = layer["keep"] * middle + wide * (
            update + lines["routed_down"] * sum(largest) * loudest.get("routed_", 0)
        )
        singles = {
            "middle": middle,
            "end": self.ending,
            "h_length": loudest[""],
            "loudest": loudest.get("routed_", 0),
            "root": turn,
            "peak": self.peak,
            "heads_root": root(size(self.Q)),
            "dense_root": root(size(self.dense)),
            "head_sum": self.head_sum(),
            "far_most": max(more["far"], default=0),
            "flat": int(not more["by_sigmoid"] and not any(more["bonus"])),
        }
        for name, x in (singles | {key + "_line": x for key, x in lines.items()}).items():
            self.fitted(name, x)
        if self.routed:
            self.fitted("largest", largest, self.rank)
