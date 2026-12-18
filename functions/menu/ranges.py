# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof for all models of a class: switches fit together, words keep their limits, and weights their formats. See FUNCTION.md.

    python3 -m functions.menu.ranges CLASS WEIGHTS OUT [--set '{...}']

starts from the words of OUT/proof.jsonl. It writes OUT/ranges.jsonl, and beside it the words that are to be committed.
"""

from itertools import filterfalse, product
from math import isqrt, prod

import numpy as np

from functions.gained.ranges import GainedRanges
from functions.ints.frame import EIGHT, FramedRanges, REACH
from functions.ints.joined import WARMTH_BITS
from functions.menu import far_wide
from functions.ints.rules import excess_planes
from functions.ints.settings import (
    CARRY_BITS,
    FACTOR_BITS,
    GROUP,
    HEAD,
    ONES,
    ROOT_BITS,
    SHARE_SHIFT,
    Steps,
    bits_for,
    holds,
    inner_code,
    weight_bits,
)
from functions.ints.wide import FINER, LIFT, NORMED, ROOT_TWO
from functions.menu import angles, hybrid, required, rules
from functions.menu.broad import Broad
from functions.menu.integer import Integer
from functions.menu.narrowed import Narrowed
from functions.super import format as quick
from functions.super.ranges import Ranges as SuperRanges
from functions.super.rules import SUPER
from plan.classed import LOW, Classed
from plan.function import axes
from plan.rooms import is_roomy
from plan.tensors import Ones, flat, size

EMBEDDING = LOW[0] - 2**22, LOW[-1] + 2**22
MOST_LOGIT = 2 ** (rules.WIDTH - 1) - (
    33 << rules.classes.UNIT
)  # No logit comes within the noise of an unused token's.


class IntegerRanges(Integer):
    """A layer's facts, as in functions/ints/frame.py. All that depends on a size reads the masks."""

    state_norm, state_bounds, reach, on_squares = (
        getattr(FramedRanges, name) for name in ("state_norm", "state_bounds", "reach", "on_squares")
    )

    def state(self, w):
        layer = self.own
        codes = {
            "q k v": (self.code, self.norms_around()["before"], "cap"),
            "gate up routed_gate routed_up": (inner_code(layer), layer["inner"], "inner_cap"),
        }
        for keys, (code, norm, name) in codes.items():
            length = (norm["target"] >> norm["shift"] + norm.get("extra", 3)) + self.menu.half_root + 2
            self.at_most(
                self.word(name) * (length * length + self.entries(self.D) * code.strays),
                (self.sum * code.half) ** 2,
                2 * bits_for(self.sum * code.half),
            )
        self.at_most(self.sum**2, self.word("often") * self.word("cap"), 60)
        for key, x in w.items():
            self.state_lines(x, key, codes, w)
        self.state_peak(layer)
        self.state_bounds(layer)
        if "join" in self.menu.settings:
            self.state_heat(layer)
        if self.menu.settings.get("held_digits"):
            self.state_digits(layer)

    def state_digits(self, layer):
        """The entries of both sums fit their bytes."""
        word, x = self.word, 2 * self.code.half + 1 << self.norms_around()["before"].get("extra", 3) - 1
        middle = (x << CARRY_BITS) + self.entries(self.Q) * word("weight") * word("peak") * (
            1 << weight_bits("o", self.settings, layer) - 1
        )
        end = word("keep") * middle * (1 << (shift := self.shift(layer)))
        for half, name in zip(layer["halves"], ("", "routed_")):
            h = word(name + "counts") * (word(name + "curve") * self.sum + (1 << half["shift"]))
            end += h.sum(h.axes) * (GROUP << weight_bits("down", self.settings, layer) - 1 + shift - half["shift"])
        for name, most, finer in ("middle", middle, 0), ("end", end, shift):
            self.at_most(most, holds(digits := self.limit(name)) << finer, 8 * digits + finer)

    def state_lines(self, x, key, codes, w):
        once = self.once
        once.within(x, -self.weight_size(x), self.weight_size(x) - 1)
        for code, _, name in (own for keys, own in codes.items() if key in keys.split()):
            gauge, inputs = axes(**{f"gauge{code.features}": code.features}), self.feature_axes(code)
            y = (self.F.public((gauge, inputs[0]), code.gauge) * x).sum(inputs[0])
            args = {"gauge": code.gauge.ravel().tolist(), "features": gauge.size, "length": size(inputs[1:])}
            y = once.stored(x, y, (x.axes[: -len(inputs)], gauge, x.axes[1 - len(inputs) :]), 3, "ints_gauge", args)
            once.room(self.word(name) - (y * y).sum(gauge, inputs[1:]), 2**44)
            if key in ("q", "k"):
                self.reach(x, y, None, None, w.get(f"first_{key}"))

    def state_peak(self, layer):
        """No sum of squares wraps, whatever the text."""
        keep, weight, shift = self.word("keep"), self.word("weight"), layer["halves"][0]["shift"]
        output = self.entries(self.Q) * (1 << 14 + weight_bits("o", self.settings, layer))
        peak = ((1 << self.code.bits + 4 + CARRY_BITS) * (keep + 1) + output * (keep + 1) * weight) * (1 << shift)
        for half, name in zip(layer["halves"], ("", "routed_")):
            self.at_most(0, self.silu_room(self.word(name + "silu")), 2 * bits_for(max(REACH)))
            h, counts = ((REACH[0] * REACH[1] + REACH[2]) * self.sum << shift - half["shift"]) + (
                1 << shift
            ), self.word(name + "counts")
            peak += (GROUP << weight_bits("down", self.settings, layer) - 1) * h * counts.sum(counts.axes)
        self.at_most(peak, self.highest_peak() << shift, bits_for(self.highest_peak() << shift))

    def state_curve(self, name, half):
        if not (m := self.routed if name else self):
            return self.word(name + "curve")
        m.at_most(m.word(name + "gates") * m.sum, m.limit(name + "reach"), bits_for(m.limit(name + "reach")))
        return FramedRanges.state_curve(m, name, half)

    def state_floor(self, layer, bound):
        """In a long class the multiplier that divides o stays large on the flattest row."""
        if "finer" in self.menu.settings:
            o, first = self.word("o"), self.place_exp(layer["exp"], bound)[2]
            self.at_most(rules.classes.LEAST_M * self.menu.longest * first * self.where_live(o.axes), o, 49)

    def state_heat(self, layer):
        """The bounds on q once more, for the warmest queries of a layer that doesn't turn. A far layer is one."""
        word, turns, shift = self.word, self.word("turns"), layer["q"]["shift"] + WARMTH_BITS
        heat = self.menu.settings["warmest"] * (1 - turns)
        self.at_most(word("q") * heat * (self.sum + 1) + 1, 2**15 - 130 << shift, 15 + shift)
        self.at_most(word("q_reach") * heat + 1, (word("q_length") - isqrt(HEAD) + 1) * (1 << shift), 22 + shift)
        self.far and self.once.holds(self.has("far") * turns)

    def heats(self):
        own = self.measured.settings["warmth"] if self.lives else None
        return self.menu.word("model/ints/heats", own and int(len({*own}) > 1), (0, 1))

    def state_warmth(self):
        """The first chunk's queries are those of short requests. Later ones are scaled by one public rule, or not at all."""
        warm, heats = self.warm(), self.heats()
        self.at_most(heats, 1, 1)
        self.holds(warm - (1 << WARMTH_BITS) - heats * self.F.public(warm.axes, [x - (1 << WARMTH_BITS) for x in rules.classes.WARMTH]))
        self.holds(warm.at({warm.axes: 0}) - (1 << WARMTH_BITS))
        self.at_most(1 << WARMTH_BITS, warm, WARMTH_BITS)
        self.at_most(warm, self.menu.settings["warmest"], WARMTH_BITS)

    def state_turn(self, root):
        turns = self.word("turns")
        self.at_most(turns * self.menu.turn + 1 - turns, root, 14)

    def word(self, name):
        word = self.told(name)
        if name.endswith(("_weights", "_least")):
            return self.once.secret(word, True)
        return self.once.secret(word) if name.removeprefix("routed_") in ("q", "k", "silu") else word

    def told(self, name):
        key, heads = name.removeprefix("routed_"), {"q": (self.query, self.H), "k": self.H}
        groups = (self.routed_neurons if name != key else getattr(self, "dense", ()))[:2]
        if key == "silu":
            [steps] = {len(Steps(half["stages"]).weights) for half in self.own["halves"]}
            left = bits_for(
                self.limit(name.replace("silu", "reach")) - sum(Steps(self.own["halves"][0]["stages"]).weights)
            )
            return self.fitted(name, None, (groups, self.three, axes(**{f"plane{left + 1 + steps}": left + 2 + steps})))
        on = (
            {"o": heads["q"]}
            | {x: (heads[x], self.C) for x in heads}
            | {f"{x}_{what}": heads[x] for x in heads for what in ("reach", "length")}
        )
        on |= dict.fromkeys(("times", "counts", "gates", "grain", "half_silu", "farthest", "curve"), groups)
        return self.fitted(name, None, on.get(key, ()))

    def norms_around(self):
        return self.own | {"before": self.settings["start"] if self.name == "layer0" else self.own["outer"]}

    def often(self, cap):
        return self.word("often")

    def at_most(self, a, b, bits):
        self.once.room(self.menu.is_on(self.unit) * (b - a), 2**bits - 1)

    def holds(self, rule):
        self.once.holds(self.menu.is_on(self.unit) * rule)

    def is_on(self):
        return self.menu.is_on(self.unit)

    def where_live(self, on):
        return prod(map(Ones, flat(on)))

    def entries(self, on):
        return self.menu.entries(on)

    def length(self, peak):
        return peak * self.menu.wide


class BroadRanges(Broad, IntegerRanges):
    """As functions/ints/wide.py's state_bounds. What a kind adds is tested where it is on."""

    often, word = IntegerRanges.often, IntegerRanges.word

    def told(self, name):
        key, groups = name.removeprefix("routed_"), (
            self.routed_neurons[:2] if name.startswith("routed_") else getattr(self, "dense", ())[:2]
        )
        E, on = (self.share, *self.E), {
            "o": self.H,
            "join": (self.H, self.partner),
            "far": (self.spans_apart, self.keys_apart),
            "largest": getattr(self, "rank", ()),
        }
        on |= {
            x + what: axes
            for x in "qk"
            for what, axes in (
                ("_weights", self.K),
                ("_least", self.K),
                ("_together", (self.H, self.others)),
                ("_squared", self.H),
                ("_most", self.H),
            )
        }
        on |= dict.fromkeys(("loudness", "peaks"), groups) | {
            "pick": self.angles,
            "bias": E,
            "bonus": E,
            "rule": (EIGHT, getattr(self, "rank", ())),
        }
        return self.fitted(name, None, on[key]) if key in on else IntegerRanges.told(self, name)

    def on_squares(self, key):
        return 1 - self.word(key + "_squared")

    def state_model(self, cap, capped):
        """Returns the squared length of the head's input."""
        last = self.settings["layers"][0]["outer"]
        length = (last["target"] >> last["shift"] + 2) + self.menu.wide + 1
        self.holds(self.last.sum(self.last.axes) - 1)
        cos, sin = self.tables_of_angles
        self.at_most(cos * cos + sin * sin, self.longest_turns * self.longest_turns, 28)
        rooms = self.menu.settings.get("lengths", {0: self.menu.settings}).values()
        if any("chunks" in room and self.family not in room.get("without", ()) for room in rooms):
            far_wide.state(self)
        self.name = "start"
        self.state_norm("outer", self.length(-EMBEDDING[0]))
        return self.is_on() * (length * length + 32 * (2 * ONES) ** 2)

    def state_norm(self, name, length):
        FramedRanges.state_norm(self, name, length)
        if name == "outer":
            self.at_most(self.word("outer_floor"), self.word("longest"), 63)

    def state_masks(self, once):
        for name in filter(self.views.get, NORMED):
            once.holds(self.views[name].is_on() * (1 - self.is_on()))
        for name in filter(self.views.get, NORMED):
            once.holds(self.views[name].is_on() * self.word("plain_" + name))
        self.holds(self.word("pick").sum(self.angles) + self.word("still") - 1)
        self.routed and once.room(self.routed.is_on() * (self.entries((self.share, *self.E)) - self.rank.size), self.most_experts())

    def state(self, w):
        layer, word, plain = self.own, self.word, 32 * ONES**2
        codes = {
            "q k v": (self.code, self.settings["start"], "cap"),
            "gate up routed_gate routed_up": (inner_code(layer), layer["inner"], "inner_cap"),
        }
        for (code, norm, name), ones in zip(codes.values(), (0, plain)):
            length = (norm["target"] >> norm["shift"] + norm.get("extra", 3)) + self.menu.half_root + 2
            squares = length * length + self.entries(self.D) * code.strays
            self.at_most(word(name) * (squares + ones), (self.sum * code.half) ** 2, 2 * bits_for(self.sum * code.half))
            if not ones:
                self.at_most(squares + plain, word("often") * code.half**2, 60)
                self.at_most(word("cap") * (squares + plain), word("head_sum") * word("head_sum") * code.half**2, 80)
                self.at_most(2**22, word("head_sum"), 24)
                planes = lambda x: excess_planes((x >> layer["v"]["shift"]) + 1, layer["v"]["bits"], layer["v"]["top"])
                self.at_most(
                    word("head_sum"),
                    max(
                        x
                        for x in range(max(self.sum, 2**22), holds(3), 256)
                        if planes(x) == planes(max(self.sum, 2**22))
                    ),
                    24,
                )
        for key, x in w.items():
            self.state_lines(x, key, codes, w)
            if key in ("o", "second_o", "down", "routed_down"):
                line, y = word(key + "_line"), x * word("loudness") if key == "down" else x
                self.at_most((y * y).sum(x.axes[x.axes.index(self.D[-1]) + 1 :]), line * line, 63)
        self.state_bounds(layer)

    def state_bounds(self, layer):
        word, at_most, views = self.word, self.at_most, self.views
        root, peak, middle, end = map(word, ("root", "peak", "middle", "end"))
        at_most((word("pick") * self.longest_turns).sum(self.angles) + word("still"), root, 14)
        for name in NORMED:
            own, factor = word(name + "_root"), word(name + "_factor")
            if views[name]:
                views[name].at_most(own * own, word(name + "_eps"), 98)
                views[name].at_most(word(name + "_target") + 1, (factor + 1) * (own + 1), 91)
            at_most(word("plain_" + name), factor, FACTOR_BITS)
        for name in "qk":
            shift, target = layer[name]["shift"], word(name + "_target")
            itself = (prod(self.same(a, b) for a, b in zip(self.H, self.others)) * word(name + "_together")).sum(
                self.others
            )
            scale, normed, most, least, reach = (
                word(name + key) for key in ("", "_squared", "_most", "_least", "_reach")
            )
            at_most(normed, self.has(name), 1)
            at_most(least * least, itself * word(name + "_weights") * 4**FINER, 49)
            at_most((1 - normed) * scale * word(name + "_factor"), scale * 2**FINER, 49)
            at_most((1 - normed) * scale * word("head_sum") * 2**FINER, scale * most, 63)
            at_most(normed * target * 2**FINER, most * least, 112)
            at_most(normed * scale * target, reach * least, 119)
            at_most(scale * most * root * ROOT_TWO, 2**15 - 131 << shift + 10, 91)
            at_most(reach * root + 1, (word(name + "_length") - isqrt(HEAD) + 1) * (1 << shift - FINER), 63)
        at_most(word("far"), word("far_most"), 42)
        lengths = (word("q_length").sum(self.query) * word("k_length")).at({self.H[-1]: self.partner})
        at_most((word("join") * lengths).sum(self.partner) + word("far_most"), bound := self.limit("score"), 70)
        if least := min(self.menu.settings.get("fixed", 0), self.menu.longest):
            angles.state_window(self, word("far"), angles.loss(bound, layer["exp"]["low"]), least)
        power, cut = self.place_exp(layer["exp"], bound)[-1], layer["o"]["shift"] - layer["v"]["bits"] + 1
        at_most(word("o") + self.menu.longest * power // 2 + 1, peak * (1 << cut), 56)
        self.state_floor(layer, bound)
        at_most(peak, 2**15 - 1, 28)
        self.routed.state_shares() if self.routed else self.keep_router()

        for half, (name, m, N) in zip(layer["halves"], self.halves(layer)):
            peaks, longest = word(name + "peaks"), word("loudest" if name else "h_length")
            m.at_most(0, self.silu_room(word(name + "silu")), 2 * bits_for(max(REACH)))
            m.at_most(
                self.state_curve(name, half) * self.sum,
                (peaks - 1) * (1 << half["shift"]) + ((1 << half["shift"]) - 1),
                49,
            )
            loud = word(name + "loudness") * peaks if name else peaks
            m.at_most(GROUP * (loud * loud).sum(peaks.axes), longest * longest, 84)
        o, wide, before = word("heads_root") * peak, self.menu.wide, self.norms_around()["before"]
        for name, on in ("heads_root", self.Q), ("dense_root", self.dense):
            at_most(self.entries(on), word(name) * word(name), 16)
        for name, most, digits in ("o", word("second_o_line") * o, 5), (
            "down",
            128 * word("dense_root") * word("h_length"),
            6,
        ):
            views[name] and views[name].at_most(most, holds(digits), 8 * digits)
            views[name] and views[name].at_most(wide * wide * most * most + word(name + "_eps"), 4**ROOT_BITS - 1, 2 * ROOT_BITS)
        at_most(
            ((before["target"] >> before["shift"] - 1) + wide) * 2**CARRY_BITS
            + wide * word("o_factor") * word("o_line") * o,
            middle,
            84,
        )
        self.state_norm("inner", middle)
        largest = word("largest")
        update = word("down_factor") * word("down_line") * word("h_length")
        if views["o"]:
            update = views["o"].is_on() * word("aside") * word("second_o_line") * o + update
        if self.routed:
            update += self.routed.is_on() * word("routed_down_line") * largest.sum(largest.axes) * word("loudest")
        at_most(word("keep") * middle + wide * update, end, 98)
        at_most(middle, holds(6), 48)
        at_most(end, holds(7), 56)
        self.state_norm("outer", end)

    def same(self, a, b):
        return self.F.public((a, b), np.eye(int(a.size), dtype=int))

    def keep_router(self):
        """The text has these numbers without experts too."""
        self.word("routed_silu")
        for name in "bias bonus rule lift by_sigmoid routed_times routed_loudness".split() if self.F.plan else ():
            [x.load(self.F.program) for x in self.menu.narrowed.runs(f"{self.name}/wide/{name}")]

    def state_shares(self):
        word, at_most, rank, F = self.word, self.at_most, self.rank, self.F
        x, bonus, count = (
            [word("rule").at({EIGHT: k}) for k in range(7)],
            word("bonus"),
            self.entries((self.share, *self.E)),
        )
        at_most(word("bias"), 4 * LIFT, 49)
        at_most(word("lift"), 2 * LIFT, 56)
        at_most(word("by_sigmoid") * 2**11 + bonus, 2**14 - 2, 42)
        self.holds(word("flat") * (word("by_sigmoid") + bonus.sum(bonus.axes)))
        score = lambda sigmoid, power: x[0] + x[1] * sigmoid + x[2] * power
        at_most(score(2**11, 2**23), 2**24 - 1, 63)
        others = score(2**11, 2**23).at({rank: self.other_rank}).sum(self.other_rank)
        at_most(x[3] + (x[4] * count + x[6] * rank.size) * 2**23 + x[5] * others, 2**56 - 1, 105)
        at_most(1, x[3] + x[4] + x[5] * (x[0] + x[2] * word("flat")).at({rank: 0}), 84)
        for corner in product((0, 2**11), (0, 2**23)):
            total = (
                x[3]
                + (x[4] + x[6] * F.public(rank, 1 * (np.arange(rank.size) < 2))) * corner[1]
                + x[5] * score(*corner)
            )
            at_most(score(*corner) * 2**SHARE_SHIFT, word("largest") * total, 119)
        inner = self.own["inner"]
        most = (
            ((inner["target"] >> inner["shift"] - 1) + 2 * self.menu.wide)
            * self.menu.wide
            * 2 ** (weight_bits("router", self.settings, {}) - 1)
        )
        at_most(most, self.limit("logit"), bits_for(self.limit("logit")))


class HybridRanges(hybrid.Hybrid):
    """Super's formats (functions/super/format.py). A line on more inputs than Super's is shorter."""

    skips_fit = SuperRanges.skips_fit

    def told(self, name):
        self.word(name.partition("_")[0])

    def state(self, w):
        once, count, D = self.once, self.menu.entries, self.D
        usual = dict.fromkeys("step x bc z q k v router latent shared_up".split(), (D, 4096)) | {
            "wide_out": ((self.group,), 8),
            "out": ((self.group,), 8),
            "o": (self.queries, 96),
            "shared_down": (self.S, 5376),
        }
        for kind, shapes in self.declared():
            for key, on in shapes.items():
                digits, form, bound, _ = quick.WEIGHTS[key]
                x, line, (least, most) = (
                    w[key],
                    flat(on[-1 - (key == "up") :]),
                    (256**digits // 255 * n for n in (-128, 127)),
                )
                once.within(
                    x,
                    *(
                        (max(least, -bound), min(most, bound))
                        if form == "entry"
                        else (0, bound) if form == "count" else (least, most)
                    ),
                )
                if key.endswith("_keep"):
                    self.F.rule(x - self.kept(x))
                if key in ("k", "v"):
                    form, bound = "length", -least * 64
                if form in ("length", "scaled"):
                    inputs, n = usual.get(key, ((), 1))
                    room = bound**2 * n
                    if key == "up":
                        room = sum(
                            self.has(name) * quick.WEIGHTS[own].bound ** 2
                            for name, own in (("two_bytes", "up"), ("three_bytes", "finer_up"))
                        )
                    scale = w[key + "_scale"] if form == "scaled" else 1
                    once.room(
                        room - count(inputs) * (x * x).sum(line) * scale * scale,
                        2 ** bits_for(bound**2 * n * (1 + (key == "up"))),
                    )
                if form == "total":
                    sizes = once.size(x, -least)
                    self.F.rule(sizes * sizes - x * x)
                    once.within(sizes.sum(line), 0, bound)
        "floor" in w and self.skips_fit(w["floor"], w["skip"])


class Ranges(rules.Menu):
    KINDS = {"ints": IntegerRanges, "super": HybridRanges, "gained": GainedRanges, "wide": BroadRanges}

    def __init__(self, settings, model, program, **options):
        super().__init__(settings, model, once=True, words_of=program, **options)

    def serves(self, m):
        """A family that no room serves is off, and only its rows' sizes are stated."""
        return not all(m.family in room.get("without", ()) for room in self.settings.get("lengths", {0: self.settings}).values())

    def is_on(self, unit):
        return (mask := self.once.mask(unit)).sum(mask.axes)

    def has(self, switch):
        return 0 if switch in self.cut else self.is_on(self.switches[switch])

    def entries(self, on):
        """How many are live."""
        return prod(
            self.once.mask(a.size, full := self.full(a)).sum(full) if a in self.roomy else int(a.size) for a in flat(on)
        )

    def schedule(self):
        F, ends = self.F, self.ends()
        self.once = once = Classed(F)
        for family in self.families.values():
            family.once = once
        self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
        layers = [self.layer(i) for i in range(self.settings["layers"])]
        self.narrowed = narrowed = Narrowed(self, layers)
        self.state_model(ends)
        narrowed.model(ends)
        for i, (views, w) in enumerate(zip(layers, self.weights(layers))):
            with F.tag(f"layer{i}"):
                F.fetch(*w.values())
                F.wait(*w.values())
                for m in filter(self.serves, views):
                    m.state(w[m.family])
                for x in (x for m in filterfalse(self.serves, views) for x in w[m.family].values()):
                    once.within(x, -self.weight_size(x), self.weight_size(x) - 1)
                narrowed.layer(i, w)
        self.state_switches(layers)
        narrowed.rules()
        required.state(self)
        for m in self.sized_by() if F.plan else ():
            F.program.told.add("mask/" + m.name, np.arange(m.room) < m.live)
        once.prove()

    def state_model(self, ends):
        F, once, width, numbers = self.F, self.once, self.entries(self.D), self.model_numbers()
        further = {m.family: m for m in self.owners}
        ints, hybrid = further.pop("ints", None), further.pop("super", None)
        self.wide, self.half_root, self.turn, cap = (
            self.word(f"model/{name}", numbers[name], (0, bits))
            for name, bits in (("wide", 8), ("half_root", 7), ("turn", 14), ("head_cap", 44))
        )
        once.room(self.wide * self.wide - width, 2**16)
        once.room(4 * (self.half_root + 1) * (self.half_root + 1) - 1 - width, 2**16)
        if ints:
            cos, sin = ints.tables_of_angles
            ints.at_most(cos * cos + sin * sin, self.turn * self.turn, 28)
        elif F.plan:
            self.turn.load(F.program)
        for m in (m for m in self.owners if hasattr(m, "steps")):
            angles.state(m)
        if ints:
            ints.state_norm("outer", ints.length(-EMBEDDING[0]))
            if "join" in self.settings:
                ints.state_warmth()
        if hybrid:
            once.holds(
                self.is_on(hybrid.unit) * (hybrid.word("start")[0] - width)
            )  # The format's margins leave no room for padding.
            once.room(
                self.is_on(hybrid.unit) * (hybrid.word("group")[1] - 4 ** (quick.INVERSE - quick.INVERSE_BITS)), 2**40
            )  # So a group's factor fits.
            picks = self.settings.get("most_picks", SUPER["chosen"])
            assert picks < 32  # Their scores' sum has five more bits than a score. The shares' sum doesn't grow with them.
            once.room(picks - self.entries(hybrid.pick), picks)

        for w in ends.embedding, ends.head:
            F.fetch(w)
            F.wait(w)
        lines, unused = ends.head["lines"], ends.head["unused"]
        once.within(ends.embedding["lines"], *EMBEDDING)
        once.within(lines, -self.weight_size(lines), self.weight_size(lines) - 1)
        once.within(unused, 0, 1)
        F.rule(unused.at({unused.axes: 0}))  # Token 0 is used.
        once.room(cap * (1 - unused) - (lines * lines).sum(ends.inputs), 2**44)
        last = self.frame["layers"][0]["outer"]
        length = (last["target"] >> last["shift"] + 2) + self.wide + 1
        squares = self.is_on(ints.unit) * 4096 * length * length if ints else 0
        squares += self.is_on(hybrid.unit) * quick.FEATURES**2 * width if hybrid else 0
        squares += sum(4096 * m.state_model(cap, getattr(ends, "capped", 0)) for m in filter(self.serves, further.values()))
        once.room(4096 * MOST_LOGIT**2 - ends.gain * ends.gain * cap * squares, 4096 * MOST_LOGIT**2)

    def state_switches(self, layers):
        once, on, owners = self.once, self.has, {m.family: m for m in self.owners}
        once.holds(sum(self.is_on(m.unit) for m in self.owners) - 1)
        for m in filterfalse(self.serves, self.owners):
            once.holds(self.is_on(m.unit))
        once.holds(1 - once.mask(self.D[0].size, full := self.full(self.D[0])).at({full: 0}))
        assert all(m.HEAD_BYTES[0] == 1 for m in self.owners)
        once.holds(
            once.mask(self.inputs[0].size, byte := self.full(self.inputs[0]))
            - sum(self.is_on(m.unit) * self.F.public(byte, m.HEAD_BYTES) for m in self.owners)
        )
        skipped = [self.plain.on(f"layer{i}", "identity", i >= self.sizes["layers"]) for i in range(len(layers))]
        skipped = [self.is_on(m.unit) if m else 0 for m in skipped]
        once.holds(skipped[0])  # A model has a layer.
        single = {a for a, room in self.roomy.items() if room == 1} - {
            self.D[0]
        }  # Rules don't see the masks of such axes.
        for views, identity, later in zip(layers, skipped, skipped[1:] + [1]):
            once.holds(identity + sum(self.is_on(m.unit) for m in views) - 1)
            type(identity) is int or once.holds(identity * (1 - later))  # Only identities follow one.
            for m in views:
                once.holds(self.is_on(m.unit) * (1 - self.is_on(owners[m.family].unit)))
                for whole, *parts in (x for x in m.PARTS if f"{m.name}/{m.family}/{x[0]}" not in self.cut):
                    once.holds(
                        on(f"{m.name}/{m.family}/{whole}") - sum(on(f"{m.name}/{m.family}/{part}") for part in parts)
                    )
                for kind, needed in m.needs_entries():
                    single -= set(needed)
                    for a in (a for a in needed if kind and is_roomy(a.size)):
                        once.holds(self.is_on(kind.unit) * (1 - once.mask(a.size, full := self.full(a)).at({full: 0})))
                if self.serves(m):
                    m.state_masks(once)
                for kind in () if self.serves(m) else m.views.values():
                    once.holds(self.is_on(kind.unit))
        for last in range(group - 1, len(layers), group) if (group := "ints" in owners and self.settings.get("group")) else ():
            if f"layer{last}/ints/block" in self.cut:
                break
            far = sum(on(f"layer{i}/ints/far") for i in range(last + 1 - group, last + 1))
            once.room(far - on(f"layer{last}/ints/block"), group)  # A whole group of ints has a far layer.
        assert not single, f"{single} may be empty in a live kind"


if __name__ == "__main__":
    rules.main(Ranges)
