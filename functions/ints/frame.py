# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One program for all models that fit a frame (spec/HIDING.md, section 5).

    python3 -m functions.ints.frame make WEIGHTS FRAME    adds the least frame for these settings to frames/
    python3 -m functions.ints.frame fill WEIGHTS FRAME    writes the model's words and private.json into WEIGHTS

A frame is a settings file without the fitted numbers, and with limits on the widths that follow from them.
Soundness rests on its numbers, so it is part of the code: commands take only the name of a file in frames/.
Framed plans from it alone. The fitted numbers are then committed words, and calls get them from private.json.
"""

import json
import sys
from collections import defaultdict
from functools import cached_property
from math import isqrt
from pathlib import Path

import numpy as np

from functions.ints.ranges import Ranges
from functions.ints.rules import Llama
from functions.ints.cells import in_cells, with_cells
from functions.ints.settings import (
    CARRY_BITS,
    CARRY_SHIFT,
    GATE_SCALES,
    GROUP,
    HEAD,
    Steps,
    bits_for,
    digits_for,
    has_own_sums,
    stream_code,
    weight_bits,
)
from plan.check import Trace
from plan.function import axes
from plan.tensors import flat, size

# The bits of a word; all others have 22. A single number is the sum of eight words, so that every card has a row.
BITS = {
    "q": 16,
    "k": 16,
    "cos": 14,
    "sin": 14,
    "o": 44,
    "gain": 44,
    "silu": 25,
    "times": 7,
    "silu_room": 53,
    "inner_eps": 90,
    "outer_eps": 90,
    "peak_room": 90,
    "inner_floor": 45,
    "outer_floor": 45,
    "norms": 90,
    "far": 38,
    "bias": 46,
    "lift": 46,
    "rule": 38,
    "loudness": 11,
    "addresses": 14,
    "serves": 1,
    "q_together": 1,
    "k_together": 1,
    "root": 14,
    "q_reach": 40,
    "k_reach": 40,
    "middle": 56,
    "end": 56,
    "longest": 56,
    "gates": 7,
    "farthest": 27,
    "curve": 24,
    "roots": 46,
    "factors": 20,
    "q_least": 19,
    "k_least": 19,
    "q_normed": 1,
    "k_normed": 1,
    "q_most": 44,
    "k_most": 44,
    "far_most": 38,
    "flat": 1,
    "largest": 16,
    "address": 14,
    "routed": 1,
    "loudest": 40,
    "peaks": 24,
    "h_length": 31,
    "o_line": 16,
    "second_o_line": 16,
    "down_line": 28,
}
FRAMES = Path(__file__).with_name("frames")
EIGHT = axes(eight=8)
REACH = 1 << 19, 1 << 10, 1 << 26  # The most that SiLU's forms a, b and v can be, under any words that leave room.
SLACK = 16  # reach^2 less a head's matrix is root root^T, but for entries up to so many times the reach.
# The row words whose rules leave one value at any width. Only these take their widths from the frame.
LOOSE = {
    "length": ("root", "rest", "room"),
    "scale": ("m", "rest", "room", "over"),
    "heads": ("top", "m", "rest", "room"),
}


def word_range(name):
    """A word plus this offset has so many bits."""
    bits = BITS.get(name.removeprefix("routed_"), 22)
    return name.endswith(("cos", "sin", "silu")) << bits - 1, bits


def word_digits(name):
    return digits_for(1 << word_range(name)[1])


def curve_planes(steps, left):
    """Those at both ends of each cell, on either side, and the sign at the far end of the last."""
    n = len(steps.starts)
    low = np.append(np.diff(steps.starts) - 1, 0)[:, None, None] * np.arange(2)[:, None] >> np.arange(left) & 1
    planes = np.concatenate([low, np.zeros((n, 2, 1), int), np.repeat(steps.planes[:, None, 1:], 2, 1)], -1)
    planes = np.pad(np.stack([planes, 1 - planes]), [(0, 0)] * 3 + [(1, 0)], constant_values=1)
    return planes, np.outer([1, -1], np.arange(2 * n) == 2 * n - 1)


class Measured(Llama):
    """Notes a model's fitted numbers, its calls' arguments and the limits that it needs."""

    OF_FRAMES = "limits", "framed"
    ROWS = 320  # Five scores take over 256 anyway, but for those in cells.
    READ_ONCE = (
        "_room",
        "/root",
        "/peak",
        "/middle",
        "/end",
        "/longest",
        "_reach",
        "_length",
        "gates",
        "grain",
        "half_silu",
        "farthest",
        "curve",
    )

    def __init__(self, settings, limits, *sizes, **options):
        if has_own_sums(settings):
            raise ValueError("a frame has one bound for all its sums")
        settings = with_reach(settings)
        self.limits, self.needs, self.private = limits, {}, {}
        if in_cells(settings):
            self.ROWS = Llama.ROWS
        self.words = defaultdict(dict)  # by layer: name -> (axes, data)
        super().__init__(settings, *sizes, **options)
        header = self.F.program.header
        self.private["config"] = {key: header["config"].pop(key) for key in ("cos", "sin")}
        header["config"]["private"] = "config"

    def limit(self, name, value=0):
        routed = self.name != "start" and self.settings["layers"][int(self.name[len("layer") :])]["router"]
        first = self.name == "layer0" and name in (
            "score",
            "heads/top",
        )  # A first layer's scores often have a far larger bound.
        name = ("start/" if self.name == "start" else "first/" if first else "routed/" if routed else "dense/") + name
        self.needs[name] = max(self.needs.get(name, 0), value)
        return self.limits.get(name, self.needs[name])

    def bound(self, name, value):
        return self.limit(name, (1 << bits_for(value + 255)) - 256)

    def table(self, name, on, fields, hashed=False, words=False, **layout):
        fields = fields | {
            field: self.limit(f"{name}/{field}", fields[field])
            for field in LOOSE.get(name.split("/")[-1], ())
            if field in fields
        }
        return super().table(name, on, fields, hashed, words, **layout)

    def stored(self, name, a, on, digits):
        return super().stored(name, a, on, self.limit(name, digits))

    def call(self, name, args, reads, writes):
        self.private[key := f"{self.name}/{name}/{next(iter(writes.values())).name}"] = args
        super().call(name, {"private": key}, reads, writes)

    def fitted(self, name, data, on=()):
        self.words[self.name][name] = (flat(on), data) if on else ((EIGHT,), [data] + [0] * 7)
        return super().fitted(name, data, on)

    def angles(self, layer):
        return (self.own_span, self.pos, self.C), (
            (self.cos, self.sin) if layer["rotary"] else (0 * self.cos + 1, 0 * self.sin)
        )

    def project(self, stream, w, layer):
        on, angles = self.angles(layer)
        self.turn = [self.fitted(name, x, on) for name, x in zip(("cos", "sin"), angles)]
        return super().project(stream, w, layer)

    def check_reach(self, reach):
        """A frame leaves each head its own room."""

    def attend(self, heads, layer):
        o = super().attend(heads, layer)
        self.peak = o.peak
        return o

    def neurons(self, before, bound, inner, w, layer):
        result = super().neurons(before, bound, inner, w, layer)
        self.leave_rooms(layer)
        self.leave_bounds(layer, bound.length)
        return result

    def outer_norm(self, V, length, norm, free=False):
        self.fitted("longest", max(isqrt(getattr(self, "ending", length) ** 2 + norm["eps"]) + 1, norm.get("floor", 0)))
        return super().outer_norm(V, length, norm, free)

    def leave_bounds(self, layer, middle):
        """Words that only the one-time proof reads: it shows that they bound what any text can reach."""
        root = isqrt(int(sum(x**2 for x in self.angles(layer)[1]).max()) - 1) + 1
        for name, x in ("root", root), ("peak", self.peak), ("middle", middle):
            self.fitted(name, x)
        for name, heads in ("q", (self.query, self.H)), ("k", self.H):
            self.fitted(name + "_reach", layer[name]["reach"], heads)
            times, bits = self.heat(name, layer)
            self.fitted(
                name + "_length",
                [(x * root * times >> layer[name]["shift"] + bits) + isqrt(HEAD) for x in layer[name]["reach"]],
                heads,
            )
        update = 0
        for half, name in zip(layer["halves"], ("", "routed_")):
            on, counts = self.words[self.name][name + "counts"]
            curve = self.leave_curve(name, half, on)
            update += sum(
                n * (x * self.sum + (1 << half["shift"])) << self.shift(layer) - half["shift"]
                for n, x in zip(counts, curve)
            )
        self.ending = layer["keep"] * middle - (
            -self.length(GROUP * update << weight_bits("down", self.settings, layer) - 1) >> self.shift(layer)
        )
        self.fitted("end", self.ending)

    def heat(self, name, layer):
        """The most by which late queries are scaled, over 2^bits. Only classes with far layers do that."""
        return 1, 0

    def leave_curve(self, name, half, on):
        words, steps, groups = self.words[self.name], Steps(half["stages"]), half["groups"]
        self.fitted(name + "gates", [g["gate"] for g in groups], on)
        self.fitted(name + "grain", [1 << g["cut"] for g in groups], on)
        self.fitted(name + "half_silu", [g["line"][0] for g in groups], on)
        self.fitted(
            name + "farthest", [max(self.sum * g["gate"] - int(steps.starts[-1]), 0) >> g["cut"] for g in groups], on
        )
        ends = self.curve_ends(
            {key: self.F.public(*words[name + key]) for key in ("silu", "farthest", "half_silu")}, steps
        )
        curve = (
            abs(Trace(self.F, {}).evaluate(ends, (*on, *(a for a in ends.axes if a not in on))))
            .reshape(len(groups), -1)
            .max(1)
            .tolist()
        )
        self.fitted(name + "curve", curve, on)
        return curve

    def shift(self, layer):
        return max(half["shift"] for half in layer["halves"])

    def curve_ends(self, w, steps):
        """A curve at both ends of each cell, on either side. The last cell ends after 'farthest' units of a."""
        *_, form, plane = w["silu"].axes
        on = axes(side=2, cell=len(steps.starts), end=2)
        planes, last = curve_planes(steps, plane.size - 2 - len(steps.weights))
        a, b, v = ((self.F.public((on, plane), planes) * w["silu"].at({form: i})).sum(plane) for i in range(3))
        return a * b + v + self.F.public(on, last) * (b + w["half_silu"]) * w["farthest"]

    def leave_rooms(self, layer):
        for name, room in self.rooms({name: self.F.public(*x) for name, x in self.words[self.name].items()}, layer):
            self.fitted(name, Trace(self.F, {}).evaluate(room, room.axes).tolist(), room.axes)

    def silu_room(self, coefs):
        *_, form, plane = coefs.axes
        return -plane.size * (coefs * coefs).sum(plane) + self.F.public(form, [x * x for x in REACH])

    def rooms(self, w, layer):
        """What a layer's words leave under their bounds. The one-time proof shows that none of this is negative.
        Then no sum of squares wraps, whatever the words are."""
        keep, weight, other = w["keep"].sum(EIGHT), w["weight"].sum(EIGHT), axes(other_eight=8)
        both = (self.F.public((EIGHT, other), [1] * 64) * w["keep"] * w["weight"].at({EIGHT: other})).sum(EIGHT, other)

        # An entry of either norm's input, in units of 2^-shift.
        shift, carried = layer["halves"][0]["shift"], 1 << self.code.bits + 4 + CARRY_BITS
        output = self.entries(self.Q) * (1 << 14 + weight_bits("o", self.settings, layer))
        peak = (carried * (keep + 1) + output * (both + weight)) * (1 << shift)
        for half, name in zip(layer["halves"], ("", "routed_")):
            counts = w[name + "counts"]
            yield name + "silu_room", self.silu_room(w[name + "silu"])
            h = ((REACH[0] * REACH[1] + REACH[2]) * self.sum << shift - half["shift"]) + (1 << shift)
            peak += (GROUP << weight_bits("down", self.settings, layer) - 1) * h * counts.sum(counts.axes)
        yield "peak_room", (self.highest_peak() << shift) - peak

    def entries(self, on):
        return size(on)

    def highest_peak(self):
        return isqrt(2**127 // self.shape["width"])


class Framed(Measured):
    """All words lie in one commitment, which opens last."""

    MEASURED = Measured

    def __init__(self, frame, *sizes, **options):
        self.blank = self.MEASURED(frame, frame["limits"], *sizes, plan=False)
        super().__init__(frame, frame["limits"], *sizes, **options)
        self.named()

    @cached_property
    def committed(self):
        def shape(name, on):
            k = next(k for k in range(len(on) + 1) if size(on[:k]) % self.F.card.size == 0)
            return on[:k], on[k:], word_digits(name)

        words = self.F.weights(
            "words",
            {
                f"{layer}/words/{name}": shape(name, on)
                for layer, own in self.blank.words.items()
                for name, (on, _) in own.items()
            },
            shape=2**22,
        )
        self.F.fetch(words)
        self.F.wait(words)
        return words

    def weight_size(self, w):
        if w.commitment.name != "words":
            return super().weight_size(w)
        offset, bits = word_range(w.name.split("/")[-1])
        return max(offset, 2**bits - offset)

    def leave_rooms(self, layer):
        """They are among the committed words."""

    def leave_bounds(self, layer, middle):
        """So are these."""

    def neurons(self, before, *args):
        after, *_ = result = Llama.neurons(self, before, *args)
        for V in before, after:
            self.F.known(V, self.highest_peak())  # by peak_room
        return result

    def fitted(self, name, data, on=()):
        word = self.committed[f"{self.name}/words/{name}"]
        return word if on else word.sum(EIGHT)


class FramedRanges(Framed, Ranges):
    def state_words(self, layers):
        for key, w in self.committed.items():
            self.name, _, name = key.split("/")
            offset, bits = word_range(name)
            if name.endswith("times"):  # Under any other value, some sums of a gate can't be laid.
                scales = range(1, self.limit(name.replace("times", "reach")) // self.sum + 1)
                self.once.member(w, tuple(GATE_SCALES // x - 1 for x in scales if GATE_SCALES % x == 0))
            else:
                self.once.within(w, -offset, 2**bits - 1 - offset)
        for i in range(*layers or [len(self.settings["layers"])]):
            self.name = f"layer{i}"
            words = {name: self.committed[f"{self.name}/words/{name}"] for name in self.blank.words[self.name]}
            for name, room in self.rooms(words, self.settings["layers"][i]):
                self.F.rule(room - self.fitted(name, None, room.axes))
            self.state_bounds(self.settings["layers"][i])
        if not layers:
            self.name = "start"
            self.state_norm("outer", self.length(1 << weight_bits("embedding", self.settings, {}) - 1))

    def word(self, name):
        on, _ = self.blank.words[self.name][name]
        return self.fitted(name, None, on != (EIGHT,))

    def at_most(self, a, b, bits):
        """b - a has at most so many bits."""
        self.once.room(b - a, 2**bits - 1)

    def where_live(self, on):
        return 1

    def holds(self, rule):
        self.F.rule(rule)

    def norms_around(self):
        i, layers = int(self.name[len("layer") :]), self.settings["layers"]
        return layers[i] | {"before": layers[i - 1]["outer"] if i else self.settings["start"]}

    def state_turn(self, root):
        self.at_most(self.word("cos") * self.word("cos") + self.word("sin") * self.word("sin"), root * root, 28)

    def state_norm(self, name, length):
        """Up to this length of its input, a norm's numbers fit their planes."""
        norm = self.settings["start"] if self.name == "start" else self.norms_around()[name]
        eps, root = self.word(name + "_eps"), self.limit(name + "/length/root")
        self.at_most((norm["target"] >> self.limit(name + "/scale/m")) ** 2, eps, 93)
        longest = 2**root - 1
        if name == "outer":
            over = self.limit("outer/scale/over")
            self.at_most(longest := self.word("longest"), 2**root - 1, root)
            self.at_most(self.word("gain") * longest + 1, 2**over - 1 << CARRY_SHIFT, over + CARRY_SHIFT)
        self.at_most(length * length + eps + 1, longest * longest, 2 * root)

    def state_bounds(self, layer):
        word, most = self.word, max(self.sum, 1 << weight_bits("first_k", self.settings, layer) - 1)
        root, peak, middle, end = map(word, ("root", "peak", "middle", "end"))
        self.state_turn(root)
        for name in "qk":
            shift = layer[name]["shift"]
            self.at_most(word(name) * (root * (isqrt(2 * most**2) + 1) + 1) + 1, 2**15 - 130 << shift, 15 + shift)
            self.at_most(
                word(name + "_reach") * root + 1, (word(name + "_length") - isqrt(HEAD) + 1) * (1 << shift), 22 + shift
            )
        self.at_most(word("boost") * word("q_length") * word("k_length"), bound := self.limit("score"), bits_for(bound))

        power, positions = self.place_exp(layer["exp"], bound)[-1], self.cos.shape[0]
        cut = layer["o"]["shift"] - layer["v"]["bits"] + 1
        self.at_most(word("o") + positions * power // 2 + 1, peak * (1 << cut), 15 + cut)
        self.state_floor(layer, bound)
        self.at_most(peak, 2**15 - 1, 15)
        before = self.norms_around()["before"]
        stream = ((before["target"] >> before["shift"] - 1) + self.length(2)) * (1 << CARRY_BITS)
        self.at_most(
            stream
            + self.length(1 << weight_bits("o", self.settings, layer) - 1)
            * self.entries(self.Q)
            * word("weight")
            * peak,
            middle,
            56,
        )
        self.state_norm("inner", middle)

        update, shift = 0, self.shift(layer)
        for half, name in zip(layer["halves"], ("", "routed_")):
            curve, counts = self.state_curve(name, half), word(name + "counts")
            update += (counts * (curve * self.sum + (1 << half["shift"]))).sum(counts.axes) * (
                1 << shift - half["shift"]
            )
        self.at_most(
            word("keep") * middle * (1 << shift)
            + self.length(GROUP << weight_bits("down", self.settings, layer) - 1) * update,
            end * (1 << shift),
            56 + shift,
        )
        self.state_norm("outer", end)

    def state_floor(self, layer, bound):
        """Only long classes have one."""

    def state_curve(self, name, half):
        """Within a cell b stands still, and a and v move together: a upward, and no faster than the argument over 'grain'."""
        w, steps = {
            key: self.word(name + key) for key in ("silu", "farthest", "half_silu", "gates", "grain", "times", "curve")
        }, Steps(half["stages"])
        *_, form, plane = w["silu"].axes
        left = plane.size - 2 - len(steps.weights)
        low = self.F.public(plane, [int(0 < i <= left) for i in range(plane.size)])
        a, b, v = (low * w["silu"].at({form: i}) for i in range(3))
        for rule in b, v - w["half_silu"] * a, w["gates"] * (1 + w["times"]) - GATE_SCALES:
            self.holds(rule)
        self.at_most(0, a, 24)
        self.at_most(
            a * w["grain"],
            self.F.public(plane, [0] + [1 << i for i in range(left)] + [0] * (plane.size - 1 - left)),
            left,
        )
        self.at_most(w["gates"] * self.sum - int(steps.starts[-1]) + 1, (w["farthest"] + 1) * w["grain"], left + 1)
        ends = self.curve_ends(w, steps)
        self.at_most(ends, w["curve"], 25)
        self.at_most(-ends, w["curve"], 25)
        self.at_most(w["curve"] * self.sum + 1, 1 << 23 + half["shift"], 23 + half["shift"])
        return w["curve"]

    def often(self, cap):
        return -(-self.sum**2 // cap)

    def on_squares(self, key):
        return 1

    def reach(self, w, y, cap, numbers, first):
        """As in ranges.py, but on committed words."""
        F, rows, times = self.F, (self.pair, *self.C), self.often(cap)
        columns, inner = (flat(axes(**{f"{name}_{axis}": axis.size for axis in rows})) for name in ("column", "inner"))
        self.name, *_, key = w.name.split("/")
        heads, bits, reach = w.axes[: w.axes.index(self.pair)], BITS["q_reach"], self.word(key + "_reach")
        on, outer, eye = (
            heads + rows + columns,
            lambda x: x * x.at({rows: columns}),
            F.public((rows, columns), np.eye(HEAD, dtype=int)),
        )

        gram, scale = outer(y).sum([axis for axis in y.axes if axis not in on]), self.word(key)
        left = (reach * reach - HEAD * SLACK * reach) * eye - scale * scale.at(
            {rows[1:]: columns[1:]}
        ) * self.on_squares(key) * (times * gram + (outer(first) if first else 0))
        raised = F.buffer("root", "field", on)
        F.call(
            "ints_root",
            {"bits": bits},
            {"matrix": F.terms.evaluate(self.where_live(heads) * (left + (reach - (1 << bits)) * eye), on)},
            {"out": raised},
        )
        root = self.once.number(raised, on, 2 << bits) - (1 << bits)
        rest = left - outer(root.at({columns: inner})).sum(inner)
        self.at_most(rest, SLACK * reach, bits + 5)
        self.at_most(-rest, SLACK * reach, bits + 5)


def with_reach(settings):
    """Without a measured reach, a head has the plain one: the root of its matrix's trace."""

    def reach(layer, norm, name):
        cap = stream_code(settings).cap(norm, settings["shape"]["width"], settings["sum"])
        most = -(-settings["sum"] ** 2 // cap) * cap + (name == "k") * 4 ** (
            weight_bits("first_k", settings, layer) - 1
        )
        squares = (np.reshape(layer[name]["scale"], (-1, HEAD // 2)).astype(object) ** 2).sum(1)
        return {"reach": [isqrt(2 * most * x) + HEAD * SLACK + 1 for x in squares]} | layer[name]

    norms = [settings["start"]] + [layer["outer"] for layer in settings["layers"]]
    return settings | {
        "layers": [
            layer | {name: reach(layer, norm, name) for name in "qk"} for layer, norm in zip(settings["layers"], norms)
        ]
    }


def blank(layer):
    """A layer's settings, with plain values for all that a frame commits."""

    def half(h):
        zeros = [0] * len(h["groups"][0]["lag"])
        group = {"gate": 1, "cut": h["stages"][0][1], "line": [0, 0], "lag": zeros, "slope": zeros, "lift": zeros}
        return {"stages": h["stages"], "groups": [group] * len(h["groups"]), "weight": 1, "shift": h["shift"]} | {
            key: [1] * len(h[key]) for key in h.keys() & {"counts"}
        }

    scales = {name: {"scale": [0] * len(layer[name]["scale"]), "shift": layer[name]["shift"]} for name in "qk"}
    o = layer["o"] | {"scale": [1 << layer["o"]["shift"]] * len(layer["o"]["scale"]), "weight": 1}
    return (
        without(layer, "more")
        | scales
        | {
            "rotary": True,
            "o": o,
            "keep": 1,
            "halves": list(map(half, layer["halves"])),
            "inner": blank_norm(layer["inner"]),
            "outer": blank_norm(layer["outer"], gain=1),
        }
    )


def without(settings, key):
    return {other: x for other, x in settings.items() if other != key}


def blank_norm(norm, **more):
    return without(norm, "floor") | {"eps": 0} | more


def blank_settings(settings):
    return settings | {
        "start": blank_norm(settings["start"], gain=1),
        "rotary": settings["rotary"] | {"theta": 1},
        "layers": [blank(layer) for layer in settings["layers"]],
    }


def make(*models, positions=1024, kind=Measured):
    frame, limits = blank_settings(models[0]), {}
    for layer in frame["layers"]:
        first = next(other for other in frame["layers"] if bool(other["router"]) == bool(layer["router"]))
        assert layer == first, f"layers of one kind differ in {[key for key in layer if layer[key] != first[key]]}"
    for _ in range(2):  # Bounds first, then the widths under these bounds.
        bounds = {name: n for name, n in limits.items() if name.endswith(("score", "reach"))}
        needs = [kind(settings, bounds, 1, 1, positions, plan=False).needs for settings in models]
        limits = {name: max(need[name] for need in needs) for name in needs[0]}
    return frame | {"limits": limits}


def fill(settings, frame, folder, positions=1024, kind=Measured, private={"config": {}}):
    model = kind(settings, frame["limits"], 1, 1, positions, plan=False)
    assert blank_settings(settings) | {"limits": frame["limits"]} == frame, "the model was converted for another frame"
    assert not (
        over := [name for name, n in model.needs.items() if n > frame["limits"][name]]
    ), f"the model is past the limits {over}"
    for layer, words in model.words.items():
        (folder / layer / "words").mkdir(parents=True, exist_ok=True)
        for name, (_, data) in words.items():
            x, digits, (offset, bits) = np.array(data, object).ravel(), [], word_range(name)
            assert not (x + offset >> bits).any(), f"{layer}: {name} doesn't fit its bits"
            for _ in range(word_digits(name)):
                digits.append(x & 255)
                x = x + 128 >> 8
            np.array(digits, np.uint8).tofile(folder / layer / "words" / name)
    (folder / "private.json").write_text(
        json.dumps(model.private | private | {"config": model.private["config"] | private["config"]})
    )


def save(frame, name):
    """Equal layers are written once."""
    kinds = [layer for i, layer in enumerate(frame["layers"]) if layer not in frame["layers"][:i]]
    FRAMES.mkdir(exist_ok=True)
    with open(FRAMES / f"{name}.json", "x") as file:
        json.dump(frame | {"layers": list(map(kinds.index, frame["layers"])), "kinds": kinds}, file)


def listed(name):
    files = {path.stem: path for path in FRAMES.glob("*.json")}
    if name not in files:
        raise ValueError(f"{name} isn't one of the frames {sorted(files)}")
    frame = json.loads(files[name].read_text())
    if "cells" in frame:
        return with_cells(listed(frame["like"]), bent=True)
    if "like" in frame:  # but for some sizes
        return (other := listed(frame["like"])) | {"shape": other["shape"] | frame["shape"]}
    kinds = frame.pop("kinds")
    return frame | {"layers": [kinds[i] for i in frame["layers"]]}


def main(task, folder, name):
    settings = json.loads(Path(folder, "settings.json").read_text())
    if task == "make":
        save(make(settings), name)
    else:
        fill(settings, listed(name), Path(folder))


if __name__ == "__main__":
    main(*sys.argv[1:])
