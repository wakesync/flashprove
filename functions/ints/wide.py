# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A frame for transformers of many kinds (FUNCTION.md, "The wide frame"). All its layers are alike.

Beside the settings of settings.py, its shape has: block (neurons), shelves (of the pool, on all cards) and ranks. A model's
layer has "more", with any of the keys of usual(), and each of its norms may have a floor.
"""

from functools import cache
from itertools import product
from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ends.layout import tiles
from functions.ints.frame import EIGHT, REACH, Framed, FramedRanges, Measured, word_range
from functions.ints.rules import curve_rules
from functions.ints.settings import (
    CARRY_BITS,
    FACTOR_BITS,
    GROUP,
    HEAD,
    NEAR,
    ONES,
    ROOT_BITS,
    SHARE_BITS,
    SHARE_SHIFT,
    SHELF,
    bits_for,
    inner_code,
    curve_range,
    place_curve,
    stream_code,
    stretched,
)
from functions.ints.small import Small, Trees
from plan.function import axes
from plan.tensors import size

NORMED = "q", "k", "o", "down"
FINER = 8  # q, k and the inner norm drop so many more bits, which the factors of the further norms add.
ROOT_TWO = 1449  # over 2^10
LIFT = 2**40  # This much on all of a router's logits makes the share of the experts' input 1.


def usual(shape):
    """A dense layer with nothing switched on."""
    return {
        "amplitude": 1,
        "frequencies": [0] * HEAD,  # by the head's parity and the pair
        "key_heads": shape["queries"] * shape["key_heads"],  # k and v repeat after so many heads
        "joined": False,  # whether two neighbouring heads are one
        "window": 0,  # the most keys that a query sees, if that is limited
        "together": 1,  # so many neighbouring heads share a norm
        "norms": {name: {"eps": 0, "target": 1} for name in NORMED},  # q and k may have "weights", and the others "on"
        "lines": dict.fromkeys(
            ("o", "second_o", "down", "routed_down"), 0
        ),  # the longest line of each, as the filler finds it
        "aside": 0,  # so many times attention's second matrix joins the layer's end
        "dense": 0,  # the neurons that have dense weights
        "runs": [],  # of routed neurons: first, count, rank, and by expert the address of the first block
        "bias": [0] * shape["experts"],
        "bonus": [0] * shape["experts"],
        "lift": 0,
        "by_sigmoid": 0,
        "chosen": 1,
        "mix": [1, 0, 0],  # a chosen expert's score, from 1, its sigmoid and its power
        "total": [1 << SHARE_SHIFT, 0, 0],
        "near": 0,
    }  # what divides it, from 1, all powers and all scores; and from the near powers


def head_caps(settings):
    return [
        stream_code(settings).cap(settings["start"], settings["shape"]["width"], settings["sum"], ones)
        for ones in (0, ONES)
    ]


def carried(before, shape):
    return (before["target"] >> before["shift"] - 1) + isqrt(shape["width"]) + 1 << CARRY_BITS


def bounds(before, layer, shape, most, peak, curve):
    """What no text can pass, from the lengths of the matrices' lines and the curve's size in each group."""
    more, (half,), root, block = (
        usual(shape) | layer.get("more", {}),
        layer["halves"],
        lambda x: isqrt(x - 1) + 1 if x else 0,
        shape["block"],
    )
    lines, groups = more["lines"], block // GROUP
    peaks = [(x * most >> half["shift"]) + 1 for x in curve]
    loudest = [
        root(GROUP * sum((n * x) ** 2 for n, x in zip(half["counts"][b : b + groups], peaks[b : b + groups])))
        for b in range(0, len(peaks), groups)
    ]
    largest = [largest_share(more, r) * (r < more["chosen"]) for r in range(shape["ranks"])]
    served = {run["first"] // block + i: run["rank"] for run in more["runs"] for i in range(-(-run["count"] // block))}
    wide, o, h = (
        isqrt(shape["width"]) + 1,
        root(HEAD * len(layer["o"]["scale"])) * peak,
        root(GROUP * sum(x * x for x in peaks)),
    )
    parts = {
        "o": wide * largest_factor(more["norms"]["o"]) * lines["o"] * o,
        "aside": wide * more["aside"] * lines["second_o"] * o,
        "down": wide * largest_factor(more["norms"]["down"]) * lines["down"] * h,
        "shares": wide * lines["routed_down"] * sum(largest[r] * loudest[b] for b, r in served.items()),
    }
    middle = carried(before, shape) + parts["o"]
    return parts | {
        "peaks": peaks,
        "loudest": loudest,
        "largest": largest,
        "routed": [int(b in served) for b in range(len(loudest))],
        "h_length": h,
        "middle": middle,
        "end": layer["keep"] * middle + parts["aside"] + parts["down"] + parts["shares"],
    }


def longest(norm):
    """Of its input. Root and floor stay under the target, so m isn't 0."""
    return isqrt(((1 << bits_for(norm["target"]) - 1) - 2) ** 2 - norm["eps"])


def largest_factor(norm):
    return norm["target"] // (isqrt(norm["eps"]) + 1)


def largest_shares(more, n):
    """The most that n shares add up to. That is a ratio of linear functions, so it is largest at a corner. An expert is near itself."""

    def at(n, sigmoid, power):
        (a, b, c), (one, powers, scores), near = (
            more["mix"],
            more["total"],
            more["near"] * (n == 1 and more["chosen"] <= 2),
        )
        score = a + b * sigmoid + c * power
        return (n * score << SHARE_SHIFT) // max(one + n * ((powers + near) * power + scores * score), 1)

    return min(n // k * max(at(k, *corner) for corner in product((0, 2**11), (0, 2**23))) for k in (1, n))


def largest_share(more, rank):
    (a, b, c), (one, powers, scores), near = more["mix"], more["total"], more["near"] * (rank < 2)
    corners = [(a + b * sigmoid + c * power, power) for sigmoid, power in product((0, 2**11), (0, 2**23))]
    return max(
        -(-(score << SHARE_SHIFT) // max(one + (powers + near) * power + scores * score, 1)) for score, power in corners
    )


class Part:
    """The fields of a table whose names have this prefix."""

    def __init__(self, t, prefix):
        self.fields = {
            name.removeprefix(prefix): planes for name, planes in t.fields.items() if name.startswith(prefix)
        }
        vars(self).update({name: t.number(planes) for name, planes in self.fields.items()}, never=t.never, bit=t.bit)
        self.form = lambda coefs, c0: t.form({self.fields["low"].start + i: c for i, c in coefs.items()}, c0)


class Wide:
    READ_ONCE = (
        *Measured.READ_ONCE,
        "_line",
        "_most",
        "_least",
        "_normed",
        "roots",
        "factors",
        "flat",
        "largest",
        "/address",
        "/routed",
        "loudest",
        "peaks",
    )
    FINER, ONES, OF_FRAMES = FINER, ONES, (*Measured.OF_FRAMES, "block", "shelves", "ranks")

    def make_axes(self, slots, positions):
        super().make_axes(slots, positions)
        F, shape, spans = self.F, self.shape, positions // 32
        self.K, self.heads = self.Q, (self.query, *self.H)
        for axis in axes(
            block=shape["neurons"] // shape["block"],
            group=shape["block"] // GROUP,
            shelf=shape["shelves"] // F.card.size,
            spot=SHELF,
            rank=shape["ranks"],
            other_rank=shape["ranks"],
            leader=2,
            normed=2 * size(self.heads) + 2,
            partner=2,
            spans_apart=spans,
            keys_apart=64,
        ):
            setattr(self, axis, axis)
        self.N["neurons"] = self.block, self.group, *self.N["neurons"][2:]

        rows, columns = tiles(F.program.header["config"])
        self.distance = F.map(self.tile, self.spans_apart, rows - columns)
        self.distance *= F.map((self.pos, self.key), self.keys_apart, 32 + np.subtract.outer(range(32), range(32)))
        numbers = np.split(np.arange(self.normed.size), [size(self.heads), -2, -1])
        self.norm_of = {
            name: F.map(self.heads if name in "qk" else (), self.normed, x) for name, x in zip(NORMED, numbers)
        }
        self.besides = {}, {}, {}  # the next call's further arguments, reads and writes

    def shapes(self, i):
        """Layers 2 i and 2 i + 1 share their experts."""
        shapes, (_, *N) = {key: on for key, on in super().shapes(i).items() if not key.startswith("routed_")}, self.N[
            "neurons"
        ]
        line = self.owner, self.shelf, self.spot, N, self.feature_axes(inner_code(self.settings["layers"][i]))
        pool = {"routed_gate": line, "routed_up": line, "routed_down": (self.owner, self.shelf, self.D, self.spot, N)}
        return shapes | {"second_o": shapes["o"], "second_down": shapes["down"]} | ({} if i % 2 else pool)

    def experts(self, i):
        return super().experts(i // 2 * 2) if i == min(i | 1, self.numbers[-1]) else []

    def also(self, args={}, reads={}, writes={}):
        for old, new in zip(self.besides, (args, reads, writes)):
            old.update(new)

    def call(self, name, args, reads, writes):
        besides, self.besides = self.besides, ({}, {}, {})
        super().call(name, *(x | more for x, more in zip((args, reads, writes), besides)))
        for role in writes:
            if role.endswith("features"):
                writes[role].finish()

    def word(self, name, on=()):
        return self.fitted(name, self.more[name], on)

    def hot_table(self, name, place, on):
        """For each token and index of 'place', a one-hot on these axes."""
        t = self.F.table(f"{self.name}/{name}", (self.slot, self.span, place), on, self.pos, {"on": 1}, place, True)
        self.layouts[t] = {"fields": {"on": 1}, "slots": size(on), "skip": 1}
        self.F.rule(t.on.sum(on) - 1)
        where = self.F.buffer(f"{self.name}/{name}/list", "list", (self.T, place))
        self.also(writes={name: t, f"{name}_list": where})
        return t, t.on.hot(on, where)

    # The norms of the stream

    def table(self, name, on, fields, *args, **options):
        more = (
            {"short": word_range("outer_floor")[1], "past": self.limit(f"{name}/root", fields["root"])}
            if name.endswith("/length")
            else {}
        )
        return super().table(name, on, fields | more, *args, **options)

    def norm_words(self, name, V, length, norm, *args, **options):
        """Since m isn't 0, the planes of m V bound V, whatever the words are. worst.py keeps an honest V short enough."""
        assert self.name == "start" or 8 << word_range(f"{name}_floor")[1] <= norm["target"]
        assert max(length or 0, norm.get("floor", 0)) <= longest(norm), "a norm's longest input, or min_rms, is too large beside its eps"
        self.F.known(
            (V * V).sum(self.D), size(self.D) * (2 * norm["target"] + (32 << norm["shift"] + self.code.bits)) ** 2
        )
        return super().norm_words(name, V, longest(norm), norm, *args, **options)

    def divisor(self, name, roots, norm):
        roots.never(roots.short, roots.past)
        self.F.rule(roots.root + 1 + roots.short - roots.past - self.fitted(f"{name}_floor", norm.get("floor", 0)))
        return roots.root + 1 + roots.short

    @cache
    def last_channels(self, code):
        last = np.arange(size(self.D[:-1])) == size(self.D[:-1]) - 1
        ones = code.encode(np.array([ONES])).tolist()
        return (
            ones,
            self.F.public(self.D[:-1], 1 - last),
            self.F.public((self.feature_axes(code)[0], self.D[:-1]), np.outer(ones, last)),
        )

    def features(self, name, code, bits):
        """The last 32 channels read as a constant, so the weights there are biases."""
        F, forms, (ones, others, constant) = self.F, self.feature_forms(code, bits), self.last_channels(code)
        f = self.stored(name, others * forms + constant, self.feature_axes(code), 1)
        f.finish = lambda: F.call("ints_ones", {"ones": ones}, {"out": f}, {"out": f})
        return f

    def with_ones(self, n):
        """The same for a fine head's input."""
        _, others, _ = self.last_channels(self.code)
        self.also({"ones": 2 * ONES})
        return others * (n - 2 * ONES) + 2 * ONES

    def outer_norm(self, V, *args, **options):
        stream = super().outer_norm(V, *args, **options)
        if self.name != "start":
            t = self.norms
            self.F.rule(t.root * t.root + t.left - self.squares - self.norm_numbers.at({EIGHT: 0}), by=stream.table)
            self.F.settle(*self.seconds)
        return stream

    # The norms on q, k and the two outputs

    def factor(self, name, squares):
        """The row word that divides by the root of these squares. Its call leaves the roots for ints_norms."""
        norm = self.more["norms"][name]
        assert (
            largest_factor(norm) < 1 << FACTOR_BITS and norm["target"] < 1 << 60
        ), f"{self.name}: the factor of {name} could leave its planes"
        self.squares += squares
        self.roots[f"{name}_roots"] = self.F.buffer(
            f"{self.name}/{name}/roots", "int", (self.T, self.norm_of[name].source, self.two), digits=7
        )
        self.also({f"{name}_norm": norm}, writes={f"{name}_roots": self.roots[f"{name}_roots"]})
        return (self.norm_of[name] * self.norms.m).sum(self.normed)

    def head_factor(self, name, sums, reach):
        norm, number = self.more["norms"][name], np.arange(size(self.heads))
        together = np.zeros((len(number), self.normed.size), int)
        together[:, self.norm_of[name].data.ravel()] = (
            number[:, None] // self.more["together"] == number // self.more["together"]
        )
        weights = self.fitted(f"{name}_weights", listed := norm.get("weights", [0] * size(self.Q)), self.Q)
        squares = (self.fitted(f"{name}_together", together, (self.heads, self.normed)) * weights * sums * sums).sum(
            self.Q
        )
        most = [
            (norm["target"] << FINER) // isqrt(x << 2 * FINER) if x else largest_factor(norm) * reach
            for x in np.reshape(listed, (-1, HEAD)).min(1)
        ]
        return self.factor(name, squares), np.array(most, object).reshape(-1, size(self.H), 1)

    def output_factor(self, name, sums, digits):
        self.seconds.append(y := self.stored(f"second_{name}/sums", sums, self.D, digits))
        self.also(writes={"second_sums": y})
        return self.factor(name, self.norm_of[name] * (y * y).sum(self.D))

    def lay_norms(self):
        t = self.norms
        self.F.rule(t.left + t.spare - 2 * t.root)
        self.floor_rules(t, self.norm_numbers.at({EIGHT: 1}), t.root + 1)
        self.call("norms", {"targets": self.more["target"]}, self.roots, {"table": t})
        return t

    # Attention

    def angles(self, layer):
        angles = np.outer(np.arange(32 * self.own_span.size), self.more["frequencies"])
        self.cos, self.sin = (np.rint(self.more["amplitude"] * f(angles)).astype(int) for f in (np.cos, np.sin))
        return (self.own_span, self.pos, self.H[-1], self.C), (self.cos, self.sin)

    def rotate(self, y):
        self.also(reads=dict(zip(("cos", "sin"), self.turn)))
        return super().rotate(y)

    def project(self, stream, w, layer):
        self.more = more = usual(self.shape) | layer.get("more", {})
        more |= {
            key: [more["norms"][name][key] for name in NORMED for _ in self.norm_of[name].data.flat]
            for key in ("eps", "target")
        }
        self.norm_numbers = self.fitted(
            "norms", more["eps"] + more["target"] + [0] * 6 * self.normed.size, (EIGHT, self.normed)
        )
        n, self.squares, self.roots, self.seconds = ROOT_BITS, 0, {}, []
        self.norms = self.table(
            "norms",
            self.normed,
            {"root": n, "left": n + 1, "spare": n + 1, "m": FACTOR_BITS, "rest": n, "room": n},
            words=True,
        )
        self.also({key: more[key] for key in ("together", "key_heads")})
        heads = super().project(stream, w, layer)
        heads.bound <<= more["joined"]
        beyond = (
            32 * self.own_span.size - more["window"] if more["window"] else 0
        )  # So many distances lose too much to have a weight.
        more["far"] = ([0] * more["window"] + [2 * heads.bound + (2 << layer["exp"]["low"])] * beyond) * (beyond > 0)
        heads.bound += max(more["far"], default=0)
        return heads

    def scores(self, products, layer):
        more, on, parity = self.more, (self.spans_apart, self.keys_apart), self.H[-1]
        join = layer["q"].get("boost", 1) * np.resize(
            np.maximum(np.eye(2, dtype=int), more["joined"]), (size(self.H), 2)
        )
        far = np.zeros(32 * self.spans_apart.size + 32, int)
        far[32 : 32 + len(more["far"])] = more["far"]
        far = self.fitted("far", far[np.add.outer(32 * np.arange(self.spans_apart.size), np.arange(64))], on)
        self.also({key: more[key] for key in ("joined", "far", "key_heads")})
        return (self.fitted("join", join, (self.H, self.partner)) * products.at({parity: self.partner})).sum(
            self.partner
        ) - (self.distance * far).sum(on)

    def output(self, stream, o, w, layer):
        self.aside = (o.value * w["second_o"]).sum(self.Q)
        V = self.stored(
            "middle",
            stream.carry * stream.x + self.output_factor("o", self.aside, 5) * (o.value * w["o"]).sum(self.Q),
            self.D,
            6,
        )
        reads = {"carry": stream.carry, "x": stream.x, "o": o.lowered, "wo": w["o"], "second": w["second_o"]}
        self.call("output", {"bits": bits_for(self.weight_size(w["o"]))}, reads, {"out": V})
        return V, SimpleNamespace(length=None)

    # The router

    def logits(self, sums, bound):
        E, offset = (self.share, *self.E), 2 * LIFT
        assert bound < LIFT and max(*map(abs, self.more["bias"]), self.more["lift"]) <= offset, "logit_bias or logit_offset is out of range"
        sums += self.fitted("bias", [b + offset for b in self.more["bias"]], E) - offset
        self.levels = self.F.stored(f"{self.name}/logits", sums, (self.T[:3], E, self.pos), 6)
        self.also({"bias": self.more["bias"]}, writes={"logits": self.levels})
        return self.levels, bound + offset

    def choose(self, logits, best, bound):
        """ranks() lays the gaps. None is negative, and one is 0."""
        E = self.share, *self.E
        assert size(E) & size(E) - 1 == 0
        choice = self.table("choice", (), {"expert": bits_for(size(E) - 1)}, words=True)
        self.gaps = size(E) * (best - logits) + self.F.public(E, range(size(E))) - choice.expert, bits_for(
            size(E) * (2 * bound + 1)
        )
        return {"choice": choice}, None

    def inner_norm(self, V, length, w, layer):
        F, inner, more, rank = self.F, super().inner_norm(V, length, w, layer), self.more, self.rank
        E, pool = (self.share, *self.E), (self.share, self.shelf, self.spot)
        picks, picked = self.hot_table("picks", rank, E)
        (shelves, shelf), (spots, spot) = self.hot_table("shelves", self.block, pool[:2]), self.hot_table(
            "spots", self.block, pool[2:]
        )
        inner.lines, ranks, near = self.ranks(inner, picked, layer)

        # A block that serves no expert has the pool's last address.
        down, serves = np.zeros((self.block.size, rank.size, size(E)), int), np.zeros(
            (8, self.block.size, rank.size), int
        )
        for run in more["runs"]:
            for i in range(-(-run["count"] // self.shape["block"])):
                at = run["first"] // self.shape["block"] + i, run["rank"]
                down[at], serves[0][at] = np.maximum(size(pool) - 1 - i - np.array(run["addresses"]), 0), 1
        address = (F.public(pool[:2], range(0, size(pool), SHELF)) * shelves.on).sum(pool[:2]) + (
            F.public(self.spot, range(SHELF)) * spots.on
        ).sum(self.spot)
        F.rule(size(pool) - 1 - address - (self.fitted("addresses", down, (self.block, rank, E)) * picked).sum(rank, E))
        serves = self.fitted("serves", serves, (EIGHT, self.block, rank))
        inner.shares = self.stored("block_shares", (serves.at({EIGHT: 0}) * ranks.m).sum(rank), self.block, 3)
        inner.hot, inner.addresses = shelf.at({self.share: self.owner}) * spot, F.buffer(
            f"{self.name}/addresses", "list", (self.T, self.block)
        )
        inner.hashed += [picks, shelves, spots, ranks, near]

        args = {key: more[key] for key in ("runs", "bonus", "lift", "by_sigmoid", "chosen", "mix", "total", "near")}
        self.call(
            "ranks",
            args,
            {"logits": self.levels},
            {"lines": inner.lines, "ranks": ranks, "near": near, "shares": inner.shares, "addresses": inner.addresses},
        )
        return inner

    def most_experts(self):
        return size((self.share, *self.E))

    def ranks(self, inner, picked, layer):
        """Lays both curves at every expert, puts the best in order and gives them their shares."""
        F, more, E, rank, (gap, G) = self.F, self.more, (self.share, *self.E), self.rank, self.gaps
        low = layer["router"]["sigmoid"]["low"] + bits_for(self.most_experts() - 1)
        curves = {
            "sigmoid": place_curve(stretched(layer["router"]["sigmoid"], low), -2 << G, 2 << G),
            "exp": place_curve(stretched(layer["exp"], low), 0, 1 << G),
        }
        fields = {f"{name}_{field}": n for name, curve in curves.items() for field, n in curve["fields"].items()} | {
            "margin": G + 15
        }
        t = F.table(f"{self.name}/lines", (self.slot, self.span, E), (), self.pos, fields, E)
        self.layouts[t] = {"fields": fields, "slots": 1, "skip": 1}
        s, cut = Part(t, "sigmoid_"), low - 16
        (logit, (sigmoid,)), (argument, (coarse, fine)) = curve_rules(s, curves["sigmoid"]), curve_rules(
            Part(t, "exp_"), curves["exp"]
        )
        L = G + 4 - cut
        level = (
            s.low[cut:]
            + 2**16 * (s.above + s.over - s.below - s.under)
            - (curves["sigmoid"]["offset"] >> cut)
            + (1 << L - 1)
        )

        r = self.table(
            "ranks",
            rank,
            {
                "step": G + 15,
                "sigmoid": 12,
                "level": L,
                "power": 23,
                "score": 24,
                "m": SHARE_BITS,
                "rest": 56,
                "room": 56,
            },
            words=True,
        )
        self.check_ranks()
        t.rule(gap - argument)
        t.never(t.exp_below, (1 << low) - 1 - t.exp_low)
        F.rule(t.exp_below.sum(E) - 1)
        t.rule(self.most_experts() * (inner.best - self.word("lift")) - (argument + logit))
        key = (self.word("by_sigmoid") * sigmoid + self.word("bonus", E)) * (1 << G)
        t.rule(
            key - r.step.at({rank: rank.size - 1}) - (argument + t.margin - (1 << G) - (1 << G + 14))
        )  # The last step is from -2^G.

        # Each rank's key is a step, plus one, over the next.
        below = np.triu(np.ones((rank.size, rank.size), int)) * (np.arange(rank.size) < rank.size - 1)
        margin = (F.public((rank, self.other_rank), below) * (r.step + 1).at({rank: self.other_rank})).sum(
            self.other_rank
        ) + (1 << G + 14)
        F.rule(picked.sum(rank) - t.margin[-1])
        past = rank.size << G + 15  # No sum of steps reaches this, so none can carry into the sigmoid.
        F.rule(
            (picked * (t.margin + past * (sigmoid + 2**12 * level))).sum(E)
            - margin
            - past * (r.sigmoid + 2**12 * r.level)
        )
        power = F.stored(f"{self.name}/powers", coarse * fine, t.axes, 3)
        F.rule((picked * power).sum(E) - r.power)

        # A later rank is near one of the first two if their logits differ by at most one NEAR-th of the larger size.
        near = self.table("near", (self.leader, self.other_rank), {"upper": L + 9, "lower": L + 9, "on": 1}, words=True)
        leads, signed = F.map(self.leader, rank, range(2)), r.level - (1 << L - 1)
        upper, lower = (leads * signed).sum(rank), signed.at({rank: self.other_rank})
        start = 1 << L + 8
        F.rule(start + NEAR * lower - (NEAR - 1) * upper - near.upper)
        F.rule(start + (NEAR - 1) * lower - NEAR * upper - near.lower)
        near.bit(2 * near.on - near.upper[-1] - near.lower[-1])

        rule = np.outer([*more["mix"], *more["total"], more["near"], 0], np.ones(rank.size, int))
        rule[:3, more["chosen"] :] = 0
        rule = self.fitted("rule", rule, (EIGHT, rank))
        mix, total = ([rule.at({EIGHT: i}) for i in rows] for rows in (range(3), range(3, 7)))
        F.rule(mix[0] + mix[1] * r.sigmoid + mix[2] * r.power - r.score)
        later = F.public((self.leader, self.other_rank), np.triu(np.ones((2, rank.size), int)))
        F.rule(
            total[0]
            + total[1] * power.sum(E)
            + total[2] * r.score.sum(rank)
            - (r.rest + r.room + 1)
            + total[3]
            * (leads * later * near.on * r.power.at({rank: self.other_rank})).sum(self.leader, self.other_rank)
        )
        F.rule(r.m * (r.rest + r.room + 1) + (r.rest - (1 << SHARE_SHIFT) * r.score))
        self.also(curves, writes={"powers": power})
        return t, r, near

    def check_ranks(self):
        """Under any logits every total is positive, and all fits its planes."""
        more, (one, powers, scores) = self.more, self.more["total"]
        score, grade = int(np.dot(more["mix"], [1, 2**11, 2**23])), (more["by_sigmoid"] << 11) + max(more["bonus"])
        total = (
            one
            + ((powers * self.shape["experts"] + more["near"] * self.rank.size) << 23)
            + scores * more["chosen"] * score
        )
        assert (
            one or powers or scores and (more["mix"][0] or more["mix"][2] and not grade)
        ), f"{self.name}: a total could be 0"
        assert (
            grade < 2**14 - 1 and score < 2**24 and total < 2**56 and largest_shares(more, 1) < 2**SHARE_BITS
        ), f"{self.name}: a share could leave its planes"

    # Neurons

    def neurons(self, before, bound, inner, w, layer):
        N, (half,), address = self.N["neurons"], layer["halves"], (self.owner, self.shelf, self.spot)
        w = self.weights(int(self.name.removeprefix("layer")) // 2 * 2) | w
        inputs = inner.features.axes[len(self.T) :]
        gate, up = (
            (inner.features * w[key]).sum(inputs)
            + (inner.hot * inner.routed_features * w["routed_" + key]).sum(address, inputs)
            for key in ("gate", "up")
        )
        gate = self.stored("gate_sums", gate, N, 3)
        writes = self.activation("", gate, up, N, half)[0] | {"gate_sums": gate}
        self.F.known(
            writes["h"], ((REACH[0] * REACH[1] + REACH[2]) * self.largest_sum() >> half["shift"]) + 1
        )  # by silu_room
        self.leave_rooms(layer)

        counted = self.fitted("loudness", half["counts"], N[:2]) * (h := writes["h"])
        V = self.fitted("keep", layer["keep"]) * before + self.word("aside") * self.aside
        self.leave_bounds(layer, None)
        V += self.output_factor("down", (h * w["second_down"]).sum(N), 6) * (counted * w["down"]).sum(N)
        V += (inner.shares * inner.hot * counted * w["routed_down"]).sum(address, N)
        V = writes["out"] = self.stored("end", V, self.D, 7)
        reads = {key: w[key] for key in w if key.endswith(("gate", "up", "down"))} | {
            "before": before,
            "aside": self.seconds[0],
        }
        reads |= {role: getattr(inner, role) for role in ("features", "routed_features", "addresses", "shares")}
        for x in self.stage(w, "routed"):  # The first layer of a pool waits for it only if it routes.
            self.F.call(
                "await",
                {"file": x.name, "private": f"{self.name}/neurons/{writes['table'].name}", "if": "runs"},
                writes={"out": x},
            )
        self.call(
            "neurons",
            {"keep": layer["keep"], "halves": [half]} | {key: self.more[key] for key in ("aside", "dense", "runs")},
            reads,
            writes,
        )
        inner.hashed.append(self.lay_norms())
        return V, SimpleNamespace(length=None), [writes["table"], inner.lines]

    def largest_sum(self):
        """It has a dense part and a routed one, and the constant channels are no longer than a norm's output."""
        assert all(
            32 * ONES**2 <= (layer["inner"]["target"] >> layer["inner"]["shift"] + 3) ** 2
            for layer in self.settings["layers"]
        )
        return 3 * self.sum

    def rooms(self, w, layer):
        yield "silu_room", self.silu_room(w["silu"])

    def leave_bounds(self, layer, middle):
        """Words that only the one-time proof reads (FramedWideRanges.state_bounds)."""
        more, words, (half,) = self.more, self.words[self.name], layer["halves"]
        rows = lambda x: [x] + [np.zeros(np.shape(x), int).tolist()] * 7
        root = isqrt(int((self.cos**2 + self.sin**2).max()) - 1) + 1
        self.fitted("roots", rows([isqrt(x) for x in more["eps"]]), (EIGHT, self.normed))
        self.fitted(
            "factors", rows([t // (isqrt(x) + 1) for t, x in zip(more["target"], more["eps"])]), (EIGHT, self.normed)
        )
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
            self.fitted(name + "_least", least.ravel().tolist(), self.Q)
            self.fitted(name + "_normed", (1 * normed).tolist(), self.heads)
            self.fitted(
                name + "_most",
                np.where(normed, over(1 << FINER), (self.head_sum() << FINER) * scale.any((1, 2))).tolist(),
                self.heads,
            )
            self.fitted(name + "_reach", reach.tolist(), self.heads)
            self.fitted(
                name + "_length", [(x * root >> layer[name]["shift"] - FINER) + isqrt(HEAD) for x in reach], self.heads
            )
        self.leave_curve("", half, words["loudness"][0])
        found = bounds(self.before(), layer, self.shape, self.sum, self.peak, words["curve"][1])
        self.fitted("address", rows(words["addresses"][1].max(2).tolist()), (EIGHT, self.block, self.rank))
        for name, on in ("largest", self.rank), ("routed", self.block), ("loudest", self.block):
            self.fitted(name, rows(found[name]), (EIGHT, on))
        self.fitted("peaks", found["peaks"], words["loudness"][0])
        self.ending = found["end"]
        singles = {key: found[key] for key in ("middle", "end", "h_length")} | {
            key + "_line": x for key, x in more["lines"].items() if key in self.shapes(self.number())
        }
        for name, x in (
            singles
            | {
                "root": root,
                "peak": self.peak,
                "far_most": max(more["far"], default=0),
                "flat": int(not more["by_sigmoid"] and not any(more["bonus"])),
            }
        ).items():
            self.fitted(name, x)

    def head_sum(self):
        """The caps on q, k and v leave out the constant channels."""
        plain, ones = head_caps(self.settings)
        return isqrt(self.sum**2 * plain // ones) + 1

    def often(self, cap):
        return -(-self.sum**2 // head_caps(self.settings)[1])

    def number(self):
        return int(self.name.removeprefix("layer"))

    def before(self):
        return ([self.settings["start"]] + [layer["outer"] for layer in self.settings["layers"]])[self.number()]


class MeasuredWide(Wide, Small, Measured):
    pass


class FramedWide(Wide, Small, Framed):
    MEASURED = MeasuredWide

    def leave_bounds(self, layer, middle):
        self.ending = 0


class FramedWideRanges(Wide, Trees, FramedRanges):
    MEASURED = MeasuredWide
    word = FramedRanges.word

    def row(self, name, k=0):
        return self.word(name).at({EIGHT: k})

    def on_squares(self, key):
        return 1 - self.word(key + "_normed")

    def state_lines(self, key, w, layer):
        """Lines are short. A block with an address has no dense weights, and the last address has none at all."""
        self.name = w.name.split("/")[0]
        if key in usual(self.shape)["lines"]:
            x, line = w * self.word("loudness") if key == "down" else w, self.word(key + "_line")
            self.at_most(
                (x * x).sum({"down": self.N["neurons"], "routed_down": self.N["neurons"][1:]}.get(key, self.Q)),
                line * line,
                63,
            )
        elif key in ("gate", "up"):
            self.F.rule(self.row("routed") * w)
        elif key in ("routed_gate", "routed_up"):
            self.F.rule(w.at({axis: axis.size - 1 for axis in (self.owner, self.shelf, self.spot)}))

    def fixes(self, key):
        """Its heads may repeat their angles, and its neurons be constants."""

    def state_norm(self, name, length):
        super().state_norm(name, length)
        self.at_most(self.word(name + "_floor"), 2 ** word_range("outer_floor")[1], 49)
        if name == "outer":
            self.at_most(self.word("outer_floor"), self.word("longest"), 63)

    def state_bounds(self, layer):
        F, word, row, at_most, (half,) = self.F, self.word, self.row, self.at_most, layer["halves"]
        root, peak, middle, end = map(word, ("root", "peak", "middle", "end"))
        factor, target = row("factors"), row("norms", 1)
        at_most(row("roots") * row("roots"), row("norms"), 98)
        at_most(target + 1, (factor + 1) * (row("roots") + 1), 91)
        at_most(word("cos") * word("cos") + word("sin") * word("sin"), root * root, 35)
        for name in "qk":
            own, shift = lambda x: (self.norm_of[name] * x).sum(self.normed), layer[name]["shift"]
            scale, normed, most, least, reach = (
                word(name + key) for key in ("", "_normed", "_most", "_least", "_reach")
            )
            at_most(least * least, own(word(name + "_together")) * word(name + "_weights") * 4**FINER, 49)
            at_most((1 - normed) * scale * own(factor), scale * 2**FINER, 49)
            at_most((1 - normed) * scale * (self.head_sum() << FINER), scale * most, 63)
            at_most(normed * own(target) * 2**FINER, most * least, 112)
            at_most(normed * scale * own(target), reach * least, 119)
            at_most(scale * most * root * ROOT_TWO, 2**15 - 131 << shift + 10, 91)
            at_most(reach * root + 1, (word(name + "_length") - isqrt(HEAD) + 1) * (1 << shift - FINER), 63)
        at_most(word("far"), word("far_most"), 42)
        lengths = (word("q_length") * word("k_length")).at({self.H[-1]: self.partner})
        at_most((word("join") * lengths).sum(self.partner) + word("far_most"), bound := self.limit("score"), 70)
        exp, cut = place_curve(layer["exp"], 0, 2 * bound), layer["o"]["shift"] - layer["v"]["bits"] + 1
        power = int(np.array(curve_range(exp, [(0, 1 << layer["exp"]["low"])] * 2))[:, 1].prod())
        at_most(word("o") + self.cos.shape[0] * power // 2 + 1, peak * (1 << cut), 56)
        at_most(peak, 2**15 - 1, 28)

        at_most(word("bias"), 4 * LIFT, 49)
        at_most(word("lift"), 2 * LIFT, 56)
        at_most(word("by_sigmoid") * 2**11 + word("bonus"), 2**14 - 2, 42)
        bonus = word("bonus")
        F.rule(word("flat") * (word("by_sigmoid") + bonus.sum(bonus.axes)))
        x, rank = [row("rule", k) for k in range(7)], self.rank
        score = lambda sigmoid, power: x[0] + x[1] * sigmoid + x[2] * power
        at_most(score(2**11, 2**23), 2**24 - 1, 63)
        others = score(2**11, 2**23).at({rank: self.other_rank}).sum(self.other_rank)
        at_most(x[3] + (x[4] * self.shape["experts"] + x[6] * rank.size) * 2**23 + x[5] * others, 2**56 - 1, 105)
        at_most(1, x[3] + x[4] + x[5] * (x[0] + x[2] * word("flat")).at({rank: 0}), 84)
        for corner in product((0, 2**11), (0, 2**23)):
            total = (
                x[3]
                + (x[4] + x[6] * F.public(rank, 1 * (np.arange(rank.size) < 2))) * corner[1]
                + x[5] * score(*corner)
            )
            at_most(score(*corner) * 2**SHARE_SHIFT, row("largest") * total, 119)
        at_most(word("addresses"), row("address"), 21)
        at_most(row("address").sum(rank), row("routed") * (SHELF * self.shape["shelves"] - 1), 21)

        peaks, loud, on = word("peaks"), word("loudness"), self.D
        at_most(
            self.state_curve("", half) * self.sum, (peaks - 1) * (1 << half["shift"]) + ((1 << half["shift"]) - 1), 49
        )
        at_most(GROUP * (peaks * peaks).sum(peaks.axes), word("h_length") * word("h_length"), 70)
        at_most(GROUP * (loud * loud * peaks * peaks).sum(self.group), row("loudest") * row("loudest"), 84)
        o, wide = (isqrt(size(self.Q) - 1) + 1) * peak, self.length(1)
        at_most(
            carried(self.before(), self.shape)
            + wide * factor.at({self.normed: self.normed.size - 2}) * word("o_line") * o,
            middle,
            84,
        )
        self.state_norm("inner", middle)
        pool = self.committed[f"layer{self.number() // 2 * 2}/words/routed_down_line"].sum(EIGHT)
        shares = (row("serves") * row("largest") * row("loudest")).sum(self.block, rank)
        update = (
            word("aside") * word("second_o_line") * o
            + factor.at({self.normed: self.normed.size - 1}) * word("down_line") * word("h_length")
            + pool * shares
        )
        at_most(word("keep") * middle + wide * update, end, 98)
        self.state_norm("outer", end)
