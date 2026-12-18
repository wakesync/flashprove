# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""reference/int_general.py against the rules of the family wide, on drawn words and weights that the commit program admits.

    python3 tests/reference_general.py [SEED ...]

The class has the listed formats in small rooms. The calls of functions/menu/model.py take the words in place of a converter's settings.
"""

import json
import os
import re
import sys
from itertools import product
from math import isqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
os.environ["TINY"] = "1"
from class_numbers import constants, small
from functions.ends import model as ends_model
from functions.ends.layout import batch, layout_bytes
from functions.ints import model as ints
from functions.ints.settings import CODES, GROUP, HEAD, Steps, curve_range, head_squares, holds, least_reach, place_curve, save
from functions.ints.wide import FINER, LIFT, NORMED, usual
from functions.menu import angles, classes, model
from functions.menu.broad import Broad
from functions.menu.held import Held, Values
from functions.menu.narrowed import Narrowed
from functions.menu.rules import LIMB, Menu
from plan.check import Trace
from plan.rooms import Mask
from reference import int_general as plain
from reference.member import member as member_of, run as passed
from reference.opening import Opening

ROOMS = dict(width=1024, heads=8, ranked=16, dense=512, neurons=256)
SMALL = dict(layers=3, channels=512, columns=256, at_once=2, families=["wide"], safeguard={"question": 3, "clear": 9})
SMALL |= dict(ends=dict(vocabulary=1024, lines=1024, start=1023))
CASES = [  # the class, its window, cards, and for each key slots, positions and whether slots are shared
    ("round", 64, 2, [(2, 64, True)]),
    ("rooms", 32, 4, [(2, 128, False), (2, 64, True)]),
    ("rooms", 64, 2, [(2, 128, True), (4, 64, False)]),
]
roots = plain.roots
up = lambda a, b: -(-a // b)
root = lambda x: isqrt(x - 1) + 1 if x else 0


def class_of(name, fixed, cards, keys):
    c = {key: x for key, x in classes.listed(name).items() if key not in ("pattern", "lengths", "room", "fewer")} | SMALL
    rooms = {str(n): dict(slots=slots, positions=n, packed=packed) for slots, n, packed in keys}
    return c | dict(fixed=fixed, cards=cards, rooms=c["rooms"] | ROOMS, lengths=rooms) | rooms[max(rooms, key=int)]


def skeleton(c, draw):
    """Sizes and switches, without numbers."""
    shape = dict(width=512 * draw.integers(1, 3), queries=1, key_heads=draw.choice([4, 8]), neurons=draw.choice([128, 256]))
    shape = {key: int(x) for key, x in shape.items()} | dict(experts=int(draw.choice(range(8, 17, c["cards"]))))
    layers = []
    for _ in range(draw.integers(1, 4)):
        q, k, o, down, routed = map(bool, draw.integers(2, size=5))
        norms = {x: {"eps": 0, "target": 1 << FINER} | ({"weights": [1] * shape["key_heads"] * HEAD} if on else {}) for x, on in (("q", q), ("k", k))}
        more = usual(shape) | {"angles": -1, "second": {"o": o, "down": down}, "chosen": int(draw.choice([1, 2, 5, 8]))}
        more["norms"] |= norms
        own = shape | {"dense": int(draw.choice([128, 256, 512]))}
        alone, both = (made := classes.unfitted(c, own, [0, 1], "wide", more=more))["settings"]["layers"]
        layers.append(both | {"halves": alone["halves"] + both["halves"][1:]} if routed else alone)
    return made | {"settings": made["settings"] | {"shape": own | {"dense": 512}, "layers": layers}}


def sizes_of(constants, opening):
    """Sizes and switches by the masks."""
    live = opening.live
    depth = sum(live(f"layer{i}/wide/block") for i in range(constants["layers"]))
    layer = lambda name: {key: bool(live(name + key)) for key in ("q", "k", "o", "down")} | {
        "tiles": (live(name + "dense"), live(name + "dense_groups")),
        "top_k": live(name + "chosen") * live(name + "experts"),
    }
    return {
        "width": constants["channels"] * live("d0"),
        "heads": 4 * live("wide_head0"),
        "experts": constants["budgets"]["cards"] * live("wide_expert"),
        "expert_tiles": live("wide_group"),
        "layers": [layer(f"layer{i}/wide/") for i in range(depth)],
    }


class Drawn:
    """Words and weights. The words that only the commit program reads are the least that serve."""

    def __init__(self, c, sizes, draw, folder):
        self.c, self.sizes, self.draw, self.folder, self.words = c, sizes, draw, folder, {}
        self.own, self.longest, self.width, self.heads = c["wide"], c["longest"], sizes["width"], sizes["heads"]
        self.layer, self.limits, self.sum = self.own["layer"], self.own["limits"], self.own["sum"]
        self.wide, self.half_root = isqrt(self.width - 1) + 1, up(root(self.width + 1), 2) - 1
        exp, window = place_curve(self.layer["exp"], 0, 2**36), 2 ** self.layer["exp"]["low"]
        self.first, self.power = (int(np.prod(curve_range(exp, [(0, x)] * 2), 0)[1]) for x in (0, window))
        self.ends()
        for i, self.on in enumerate(sizes["layers"]):
            self.name = f"layer{i}/wide/"
            self.block(self.own["start"] if i == 0 else self.layer["outer"])

    def number(self, bits, shape=()):
        """Of any size, often an extreme."""
        size = self.draw.integers(0, bits + 1, shape)
        x = np.frompyfunc(lambda n, u: int(u * 2**50) << n >> 50, 2, 1)(size, self.draw.random(shape))
        return np.where(self.draw.random(shape) < 0.1, 2**bits - 1, x) if shape else 2**bits - 1 if self.draw.random() < 0.1 else int(x)

    def under(self, bits, most, shape=()):
        """Mostly near the bound, so that it shows."""
        most = np.minimum(np.array(most, object), 2**bits - 1)
        near = most - most * self.draw.integers(100, size=shape).astype(object) // 200 if shape else most - most * int(self.draw.integers(100)) // 200
        x = np.where(self.draw.random(shape) < 0.7, near, np.minimum(self.number(bits, shape), most))
        return x if shape else int(x)

    def put(self, **words):
        self.words |= {self.name + key: x for key, x in words.items()}

    def matrix(self, key, bits, *shape):
        """Each line has a size of its own, and some have few large entries."""
        size = 2 ** self.draw.uniform(0, bits, (*shape[:-1], 1)) * (self.draw.random(shape) < self.draw.choice([0.02, 1], (*shape[:-1], 1)))
        x = np.rint(self.draw.normal(size=shape) * size).clip(-(2 ** (bits - 1)), min(2 ** (bits - 1) - 1, holds((bits + 7) // 8))).astype(np.int64)
        return self.keep(key, bits, x)

    def keep(self, key, bits, x):
        save(self.folder / (self.name + key), x, (bits + 7) // 8)
        return x

    def coded(self, key, code, lines, cap):
        x = code.shorten(self.matrix(key, 8, lines, code.features * self.width), cap)
        return self.keep(key, 8, x)

    def norm(self, name, norm, length):
        """eps, floor and gain, for inputs up to this length."""
        least, most = (norm["target"] >> self.limit(name + "/scale/m")) ** 2, 2 ** self.limit(name + "/length/root") - 1
        eps = min(max(self.number(90) * int(self.draw.integers(2)), least), most**2 - length**2 - 1)
        assert eps >= least, "no room for the norm"
        self.put(**{name + "_eps": eps, name + "_floor": (floor := min(self.number(34) * int(self.draw.integers(2)), most))})
        if name == "outer":
            longest = max(root(length**2 + eps + 1), floor)
            usual = (2 ** self.draw.uniform(46, 58)) // max(isqrt(eps), floor, length >> 12)
            self.put(longest=longest, gain=min(int(usual), 2**44 - 1, ((2 ** self.limit("outer/scale/over") - 1 << 32) - 1) // longest))

    def limit(self, name):
        return self.limits["start/" * self.name.startswith("start") + name]

    def ends(self):
        c, draw, T = self.c, self.draw, self.longest
        self.name, (low, high) = "", c["ends"]["embedding"]
        lines = self.matrix("embedding/lines", 24, c["ends"]["lines"], self.width).clip(low, high)
        self.keep("embedding/lines", 24, lines)
        unused = self.keep("head/unused", 8, 1 * (draw.random(len(lines)) < 0.2) * (np.arange(len(lines)) > 9))
        outer, gain = self.layer["outer"], int(draw.choice([0, 1, 3, 127]))
        length = (outer["target"] >> outer["shift"] + 2) + self.wide + 1
        cap = min(c["ends"]["most_logit"] ** 2 // (max(gain, 1) ** 2 * (length**2 + 32 * 1024**2)), 2**44 - 1)
        head = self.matrix("head/lines", 15, len(lines), self.width) * (1 - unused[:, None])
        while (long := (head**2).sum(1) > cap).any():
            head[long] = np.trunc(head[long] / 2)
        self.keep("head/lines", 15, head)
        self.name = "model/"
        self.put(gain=gain, wide=self.wide, half_root=self.half_root, turn=0, head_cap=cap)

        self.name = "model/wide/"
        b = (draw.random((2, 128)) < 0.9).astype(object) << angles.TURN
        turn = draw.uniform(0, 2 * np.pi, b.shape)
        z = [np.frompyfunc(int, 1, 1)(f(turn) * b.astype(float)) for f in (np.cos, np.sin)]
        within, spans = [(b, 0 * b)], [(draw.integers(512, 2 ** draw.integers(10, 14, b.shape) - 2).astype(object) << angles.SPAN, 0 * b)]
        for _ in range(32):
            within.append(angles.cut(angles.times(within[-1], z), angles.TURN))
        step = within.pop()
        for _ in range(T // 32 - 1):
            spans.append(angles.cut(angles.times(spans[-1], step), angles.TURN))
        B, A = (np.array(x).transpose(1, 2, 0, 3) for x in (within, spans))
        table = angles.cut(angles.times(A[:, :, :, None], B[:, :, None]), angles.TURN + angles.SPAN)
        for i, part in enumerate(("cos", "sin")):
            self.put(**{part: table[i], "within_" + part: B[i], "step_" + part: step[i], "span_" + part: A[i]})
        self.turns = [root(int(x.max())) for x in table[0] ** 2 + table[1] ** 2]
        self.put(root=np.array(self.turns), last=np.eye(n := self.width // c["channels"], dtype=int)[draw.integers(n)])
        self.name = "start/wide/"
        self.norm("outer", self.own["start"], -low * self.wide)

    def further_norm(self, name, most):
        """Its factor is at most so large."""
        if not self.on[name]:
            plain = self.under(20, most)
            return self.put(**{"plain_" + name: plain, name + "_factor": plain}) or plain
        eps = self.number(90) if self.draw.random() < 0.3 else 2 ** int(self.draw.integers(40, 70)) + self.number(30)
        target = self.under(60, (min(most, 2**20 - 1) + 1) * (isqrt(eps) + 1) - 1)
        factor = target // (isqrt(eps) + 1)
        self.put(**{f"{name}_{key}": x for key, x in dict(eps=eps, target=target, root=isqrt(eps), factor=factor).items()})
        return factor

    def side(self, name, lines, first, turn, head_sum, often):
        """q or k. Returns the heads' lengths."""
        draw, H, shift = self.draw, self.heads, self.layer[name]["shift"]
        squared = draw.integers(2, size=H) * self.on[name]
        weights, together = self.number(22, (H, HEAD)), draw.integers(2, size=(H, H))
        if draw.random() < 0.7:
            squared, weights = squared | self.on[name], draw.integers(2**10, 2**11, (H, HEAD)).astype(object) << int(draw.integers(12))
        weights[squared > 0], together[np.diag_indices(H)] = np.maximum(weights[squared > 0], 2**10), np.maximum(together.diagonal(), squared)
        factor = self.further_norm(name, 2**20 if squared.all() else 2**FINER)
        least = roots(weights * together.diagonal()[:, None] << 2 * FINER)
        target = self.words.get(self.name + name + "_target", 0)
        if squared.any() and target >> 36 >= (lowest := least[squared > 0].min()):
            target = self.words[self.name + name + "_target"] = (lowest << 36) - lowest
            self.words[self.name + name + "_factor"] = target // (self.words[self.name + name + "_root"] + 1)
        most = np.where(squared, up(target << FINER, np.maximum(least, 1)).max(1), head_sum << FINER)
        scale = self.under(16, (2**15 - 131 << shift + 10) // np.maximum(most * turn * 1449, 1)[:, None], (H, 64))
        y = (CODES[self.own["code"]].gauge @ lines.astype(float)).reshape(H, HEAD, -1)
        reach = least_reach(head_squares((y @ y.swapaxes(1, 2)).astype(np.int64), often, scale * (1 - squared[:, None]), first))
        reach = np.maximum(np.array(reach, object), squared * up(np.tile(scale, 2) * target, np.maximum(least, 1)).max(1))
        length = up(reach * turn + 1, 1 << shift - FINER) + 10
        found = dict(squared=squared, weights=weights, together=together, least=least, most=most, reach=reach, length=length)
        self.put(**{name: scale}, **{f"{name}_{key}": x for key, x in found.items()})
        return length

    def curves(self, name, half, n):
        """Forms on the planes of steps. Returns the bounds on h."""
        draw, steps = self.draw, Steps(half["stages"])
        left = max(self.limits[name + "reach"] - sum(steps.weights), steps.weights[-1] - 1).bit_length()
        gates, grain = draw.choice([1, 2, 3, 4, 6, 8, 12, 16], n), 2 ** draw.integers(12, 19, n) + draw.integers(2, size=n)
        farthest, slope = np.maximum(up(gates * self.sum - int(steps.starts[-1]) + 1, grain) - 1, 0), draw.integers(-99, 99, n)
        low = (2 ** np.arange(left) // grain[:, None] * draw.choice([0.9, 1], (n, left))).astype(int)
        forms = np.zeros((n, 3, left + 2 + len(steps.weights)), object)
        forms[:, :, [0, *range(left + 1, forms.shape[2])]] = self.number(24, (n, 3, len(steps.weights) + 2)) * draw.choice([-1, 1], (n, 3, len(steps.weights) + 2))
        ends = np.append(np.diff(steps.starts) - 1, 0)[:, None, None] * np.arange(2)[:, None] >> np.arange(left) & 1
        planes = np.concatenate([ends, np.zeros((len(ends), 2, 1), int), np.repeat(steps.planes[:, None, 1:], 2, 1)], -1)
        planes = np.pad(np.stack([planes, 1 - planes]), [(0, 0)] * 3 + [(1, 0)], constant_values=1).reshape(-1, forms.shape[2])
        last = np.outer([1, -1], np.arange(len(planes) // 2) == len(planes) // 2 - 1).ravel()
        while True:
            forms[:, 0, 1 : left + 1], forms[:, 2, 1 : left + 1] = low, slope[:, None] * low
            a, b, v = (forms @ planes.T).swapaxes(0, 1)
            curve = abs(a * b + v + last * (b + slope[:, None]) * farthest[:, None]).max(1)
            wide = forms.shape[2] * (forms**2).sum(2) > np.square(self.c["numbers"]["REACH"], dtype=object)
            if not (wide := wide | (curve * self.sum + 1 > 1 << 23 + half["shift"])[:, None]).any():
                break
            forms[wide] = np.sign(forms[wide]) * (abs(forms[wide]) * 2 // 3)
            steep = wide[:, 2] & (draw.random(n) < 0.2)
            slope[steep], low[wide[:, 0] & (draw.random(n) < 0.05)] = slope[steep] // 2 + (slope[steep] < 0), low[0] // 2 * 0
        found = dict(silu=forms, times=96 // gates - 1, gates=gates, grain=grain, half_silu=slope, farthest=farthest, curve=curve)
        found["peaks"] = (curve * self.sum >> half["shift"]) + 1
        self.put(**{name + key: x for key, x in found.items()})
        return found["peaks"]

    def router(self):
        """Returns the sum of the largest shares."""
        draw, E = self.draw, self.sizes["experts"]
        flat = int(draw.integers(2))
        by_sigmoid = int(draw.integers(8)) * (1 - flat)
        bonus = np.minimum(self.number(14, E), 2**14 - 2 - 2**11 * by_sigmoid) * (1 - flat)
        lift = int(draw.choice([0, LIFT, 2 * LIFT, self.number(33)]))
        bias = np.clip(2 * LIFT + lift + self.number(int(draw.choice([20, 33, 42])), E) * draw.choice([-1, 1], E), 0, 4 * LIFT)
        x = self.number(38, (8, 8)) * (draw.random((8, 8)) < 0.7)
        x[2] = np.minimum(x[2], 1)
        x[1] = np.minimum(x[1], 2**13 - 1 - (x[2] << 12))
        x[0] = np.minimum(x[0], 2**24 - 1 - (x[1] << 11) - (x[2] << 23))
        x[4:7] >>= 13
        while True:
            scores = [(x[0] + x[1] * s + x[2] * p, p) for s, p in product((0, 2**11), (0, 2**23))]
            corners = [(score << 32, (x[4] + x[6] * (np.arange(8) < 2)) * p + x[5] * score) for score, p in scores]
            least = np.max([1 - x[4] - x[5] * (x[0, 0] + x[2, 0] * flat), *(up(a, 2**16 - 1) - b for a, b in corners)], 0)
            if not (large := least >= 2**38).any():
                break
            x[:3, large] //= 2
        x[3] = np.maximum(x[3], least)
        largest = np.max([up(a, np.maximum(x[3] + b, 1)) for a, b in corners], 0)
        by_card = lambda y: y.reshape(self.c["budgets"]["cards"], -1)
        self.put(flat=flat, by_sigmoid=by_sigmoid, bonus=by_card(bonus), lift=lift, bias=by_card(bias), rule=x, largest=largest)
        twins = draw.integers(E, size=E) if draw.random() < 0.5 else range(E)  # Their logits tie.
        self.put(bias=by_card(bias[twins]))
        self.keep("router", 16, self.matrix("router", 16, E, self.width)[twins])
        return largest.sum()

    def line(self, key, bits, shape, most, times=1):
        """A matrix whose lines are at most so long."""
        x = self.matrix(key, bits, *shape)
        while (long := ((x * times).astype(object) ** 2).sum(-1) > most**2).any():
            x[long] = np.trunc(x[long] / 2)
        self.keep(key, bits, x)
        self.put(**{key + "_line": (line := root(int(((x * times).astype(object) ** 2).sum(-1).max())))})
        return line

    def block(self, before):
        draw, layer, on, H, wide, plain = self.draw, self.layer, self.on, self.heads, self.wide, 32 * 512**2
        codes = CODES[self.own["code"]], CODES[layer["inner"]["code"]]
        squares = [
            ((norm["target"] >> norm["shift"] + 3) + self.half_root + 2) ** 2 + self.width * code.strays
            for code, norm in zip(codes, (self.own["start"], layer["inner"]))
        ]
        cap, inner_cap = ((self.sum * 1024) ** 2 // (x + y) for x, y in zip(squares, (0, plain)))
        cap = min(cap, 8_380_000**2 * 2**20 // (squares[0] + plain))
        head_sum, often = max(root(up(cap * (squares[0] + plain), 2**20)), 2**22), up(squares[0] + plain, 2**20)
        pick = np.eye(3, dtype=int)[draw.integers(3)]
        turn = max(int(pick @ [*self.turns, 1]), 1)
        self.put(cap=cap, inner_cap=inner_cap, head_sum=head_sum, often=often, pick=pick[:2], still=pick[2], root=turn)
        q, k, _ = (self.coded(key, codes[0], H * HEAD, cap) for key in "qkv")
        first, _ = (self.matrix("first_" + key, 23, H, HEAD) for key in "kv")
        lengths = self.side("q", q, None, turn, head_sum, often) * self.side("k", k, first, turn, head_sum, often)

        bound, window = self.limits["score"], draw.integers(self.c["fixed"], self.longest + 9)
        lost = angles.loss(bound, layer["exp"]["low"]) * (window < self.longest)
        distance = 32 * np.arange(self.longest // 32)[:, None] + np.arange(64) - 32
        join = self.under(22, (bound - lost) // 2 // np.repeat(lengths.reshape(-1, 2), 2, 0), (H, 2))
        cut = layer["o"]["shift"] - layer["v"]["bits"] + 1
        most = (2**15 - 1 << cut) - self.longest * self.power // 2 - 1
        o = np.maximum(self.under(44, most, H), 18 * self.longest * self.first * ("finer" in self.c))
        peak, heads_root = up(o.max() + self.longest * self.power // 2 + 1, 1 << cut), root(H * HEAD)
        self.put(far=lost * (distance >= window), far_most=lost, join=join, o=o, peak=peak, heads_root=heads_root)

        o, carried = heads_root * peak, ((before["target"] >> before["shift"] - 1) + wide) * 2**24
        line = self.line("o", 10, (self.width, H * HEAD), 2**16 - 1)
        second = self.line("second_o", 10, (self.width, H * HEAD), min(holds(5) // o, 2**16 - 1)) if on["o"] else 0
        middle = carried + wide * self.further_norm("o", (holds(6) - carried) // (wide * max(line, 1) * o)) * line * o
        self.norm("inner", layer["inner"], middle)

        room, tiles = min(holds(7), 2**54) // 4, int(np.prod(on["tiles"]))
        keep, aside = min(self.number(22), room // middle), min(self.number(22), room // (wide * max(second, 1) * o))
        [self.coded(key, codes[1], tiles * GROUP, inner_cap) for key in ("gate", "up")]
        peaks, loudness = self.curves("", layer["halves"][0], tiles), self.number(11, tiles)
        h, dense_root = root(GROUP * (peaks**2).sum()), root(tiles * GROUP)
        line = self.line("down", 10, (self.width, tiles * GROUP), room // (wide * h), np.repeat(loudness, GROUP))
        if on["down"]:
            self.matrix("second_down", 8, self.width, tiles * GROUP)
        end = keep * middle + wide * (aside * second * o + self.further_norm("down", room // (wide * max(line, 1) * h)) * line * h)
        self.put(keep=keep, aside=aside, loudness=loudness, h_length=h, dense_root=dense_root, middle=middle)
        for key in "silu times gates grain half_silu farthest curve peaks loudness".split():
            x = self.words[self.name + key]
            self.words[self.name + key] = x.reshape(*on["tiles"], *x.shape[1:])
        if on["top_k"]:
            E, tiles, largest = self.sizes["experts"], self.sizes["expert_tiles"], self.router()
            [self.coded(key, codes[1], E * tiles * GROUP, inner_cap) for key in ("routed_gate", "routed_up")]
            peaks, loudness = self.curves("routed_", layer["halves"][1], tiles), self.number(11, tiles)
            loudest = root(GROUP * ((loudness * peaks) ** 2).sum())
            line = self.line("routed_down", 10, (E * self.width, tiles * GROUP), room // max(wide * largest * loudest, 1))
            end += wide * line * largest * loudest
            self.put(routed_loudness=loudness, loudest=loudest)
        self.put(end=end)
        self.norm("outer", layer["outer"], end)


def committed(c, member, words):
    """The class's list of words, with these on their live entries."""
    found = {}

    class Listing(Menu):
        def told(self, name, on, data, limits):
            if not name.endswith(("/low", "/high")):
                data = words.get(name)
            word = super().told(name, on, data, limits)
            found.update({name: word.data.astype(np.int64)} if limits[1] <= LIMB else {})
            return word

    class Admitted(Listing, Held):
        def schedule(self):
            ends, once = self.ends(), Values(self.F, self.folder)
            self.once, once.reads = once, True
            for family in self.families.values():
                family.once = once
            self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
            layers = [self.layer(i) for i in range(self.settings["layers"])]
            self.narrowed = Narrowed(self, layers, strict=True)
            self.state_model(ends)
            for i, w in enumerate(self.weights(layers)):
                once.name = f"layer {i}"
                [m.state(w[m.family]) for m in layers[i] if m.lives]
            self.state_switches(layers)

    Admitted(c, member, words["folder"])
    Listing(c, member, trial=True, plan=False)
    return found | {name: 1 * (np.arange(x.room) < x.live) for name, x in Mask.made.items() if not x.unit}


class Given(Broad):
    def fitted(self, name, data, on=()):
        own = super().fitted(name, data, on)
        if (x := self.menu.given.get(f"{self.name}/wide/{name}")) is None:
            return 0 * own
        return self.F.public(own.axes, np.reshape(x, [a.size for a in own.axes])) if np.ndim(x) else int(x)

    def run(self, name, args, reads, writes):
        super().run(name, args | {"layer": self.name}, reads, writes)


class Opened(Menu):
    KINDS = {"wide": Given}

    def __init__(self, c, member, given):
        self.given, self.caps = given, []
        super().__init__(c, member, True, plan=False)

    def word(self, name, value, limits):
        return self.given[name]

    def probe(self, guard, stream, caps):
        self.caps.append(caps)

    def ends(self):
        self.both = super().ends()
        self.both.own |= {"gain": self.given["model/gain"], "used": self.both.vocabulary}
        return self.both


class Planes(Steps):
    def forms(self, group, x):
        fields, forms = self.fields(x), group["forms"].astype(np.int64)
        left = forms.shape[1] - 2 - len(self.weights)
        planes = [fields[key][..., None] >> np.arange(n) & 1 for key, n in (("left", left), ("sign", 1), ("steps", len(self.weights)))]
        return tuple(form[0] + np.concatenate(planes, -1) @ form[1:] for form in forms)


class Worded(model.Broad):
    """The calls, with their numbers from the words."""

    def __init__(self, args, bufs, config):
        super().__init__(a := dict(args), bufs, config)
        self.words, self.word = config["words"], lambda name: config["words"].get(f"{a.get('layer')}/wide/{name}", 0)
        word, norm = self.word, "outer" if "gain" in a else "inner"
        a |= {key: word(name) for key, name in dict(eps=norm + "_eps", floor=norm + "_floor", gain="gain", keep="keep").items() if key in a or key == "floor"}
        a |= {key: word(key) for key in ("aside", "lift", "by_sigmoid") if key in a}
        a |= {key: np.ravel(word(key)).astype(np.int64) - 2 * LIFT * (key == "bias") for key in ("bias", "bonus") if key in a}
        for name in NORMED:
            a[name + "_norm"] = {"eps": word(name + "_eps"), "target": word(name + "_target") + word("plain_" + name)}
        a |= {"target": word(a["which"] + "_target")} if "which" in a else {}
        a |= {key: a[key] | {"scale": word(key).astype(np.int64)} for key in "qk" if key in a}
        a |= {"scale": word("o").tolist()} if "exp" in a and "scale" in a else {}
        if "mix" in a:
            rule, self.chosen = word("rule").astype(np.int64), a["chosen"]
            a |= dict(mix=rule[:3], total=rule[3:6], near=rule[6, :2], chosen=8)
        for i, (half, name) in enumerate(zip(a.get("halves", ()), ("", "routed_"))):
            forms, times, counts = (word(name + key) for key in ("silu", "times", "loudness"))
            groups = [dict(forms=x, gate=96 // (1 + int(n))) for x, n in zip(forms.reshape(-1, *forms.shape[-2:]), times.ravel())]
            n = len(half["groups"]) // len(groups)
            a["halves"] = [*a["halves"][:i], half | dict(groups=groups * n, counts=[*map(int, counts.ravel())] * n), *a["halves"][i + 1 :]]
        end = (int(self.words["model/wide/last"].argmax()) + 1) * config["channels"]
        self.constant = slice(end - 32, end)

    def ones(self):
        self.bufs["out"].reshape(self.tokens, len(self.args["ones"]), -1)[..., self.constant] = np.c_[self.args["ones"]]

    def head_input(self):
        n = self.rows("x") + 3 >> 3
        n[:, self.constant] = self.args["ones"]
        self.put(out=n)

    def normed(self, name, sums):
        y = sums.reshape(self.tokens, -1, HEAD)
        if f"{name}_roots" not in self.args["kinds"]:
            return self.word("plain_" + name) * y
        return self.factor(name, (y.astype(object) ** 2 * self.word(name + "_weights")).sum(-1) @ self.word(name + "_together").T) * y

    def project(self):
        turn = [np.tensordot(self.word("pick"), self.words["model/wide/" + f], 1).reshape(-1, HEAD) for f in ("cos", "sin")]
        turn = (x[: self.config["positions"]].astype(np.int64) for x in (turn[0] + self.word("still"), turn[1]))
        self.bufs = self.bufs | dict(zip(("cos", "sin"), turn))
        self.args["kinds"] = [f"{x}_roots" for x in "qk" if self.config["sizes"]["layers"][int(self.args["layer"][5:])][x]]
        ints.Call.project(self)

    def scores(self, products):
        n, join = np.arange(self.config["positions"]), self.word("join").astype(np.int64)
        far = self.word("far")[np.maximum(n[:, None] // 32 - n // 32, 0), 32 + n[:, None] % 32 - n % 32]
        pairs = products.reshape(len(products), -1, 1, 2, len(n), len(n))
        mixed = (join.reshape(-1, 2, 2, 1, 1) * pairs).sum(3).reshape(products.shape)
        return mixed - far * (n[:, None] // 32 >= n // 32)

    def lay_blocks(self, picks, shares):
        self.put(addresses=picks[:, : self.chosen], shares=shares[:, : self.chosen])


def call(name, args, bufs, config):
    if name.startswith("ints_"):
        return getattr(Worded(args, bufs, config), name[5:])()
    model.call(name, args, bufs, config)


def requests_for(c, draw):
    slots, n = c["cards"] * c["slots"], c["positions"]
    texts = draw.integers(1024, size=(slots * 4, n - 5)).tolist()
    found = [{"seed": draw.bytes(32).hex(), "temperature": 256, "prompt": [1023, *x[:9]], "reply": x[9:]} for x in texts]
    if not c["packed"]:
        return found[:slots]
    short = [r | {"reply": r["reply"][: [12, 40, 70, 23][i % 4]]} for i, r in enumerate(found)]
    return sorted(batch(short, slots, n // 32, 3)[:-1], key=lambda r: r["number"])


def compare(c, member, drawn, opening, sizes, draw, filled):
    made, requests = Opened(c, member, drawn.words), requests_for(c, draw)
    trace, spans = Trace(made.F, {}), c["positions"] // 32
    first = np.zeros((c["cards"], c["slots"] * spans), int)
    if made.layout:
        first = np.frombuffer(layout_bytes(requests, c["cards"], c["slots"], spans), "<u4").reshape(c["cards"], -1)
        trace.buffer(made.layout.first)[:], trace.buffer(made.layout.depth)[:] = first, np.arange(first.shape[1]) % spans - first
    unused = opening.lines("head/unused", 1, 1024)[0]
    ends_model.counted = lambda args, logits: (ends_model.as_logits(args, logits) - (unused << 31), args["unit"] - 10)
    more = {"request_lines": requests, "words": drawn.words, "channels": c["channels"], "sizes": sizes}
    trace.run(call, drawn.folder, made.F.program.header["config"] | more)
    faults = [x for x in trace.faults() if not re.match(r"the digits of \S*[/_][abs]:", x)]  # The prover keeps these short.
    assert not faults, "\n".join(faults)

    by_row = lambda a, *on: trace.evaluate(a, (*made.T, *on)).reshape(first.size * 32, -1)
    [X] = [a for a in made.F.stores if a.name == "head/input"]
    ends = made.both
    tokens, taps = by_row(ends.fed)[:, 0].astype(int), [by_row(s.x, *made.D) for s in made.streams]
    logits = by_row(ends.logits(X, ends.head["lines"]) - ends.drop, *ends.V) >> 11
    capped = by_row(sum(made.caps))[:, 0] > 0
    text = np.repeat(np.arange(first.size) // spans * spans + first.ravel(), 32)
    stored = lambda *ends: [by_row(a, *a.axes[len(made.T) :]) for a in made.F.stores if a.name.endswith(ends)]
    sums, norm, seen = stored("embedded", "/middle", "/end"), plain.rms_norm, []
    plain.rms_norm = lambda V, *more: seen.append(V) or norm(V, *more)
    for rows in (np.flatnonzero(text == x) for x in np.unique(text)):
        seen.clear()
        own = passed(filled, tokens[rows])
        assert all((a == b[rows]).all() for a, b in zip(seen, sums, strict=True)), "the sums differ"
        assert all((a == b[rows]).all() for a, b in zip(own.taps, taps, strict=True)), "the taps differ"
        assert (own.logits(range(len(rows))) == logits[rows]).all() and (own.capped == capped[rows]).all()
    plain.rms_norm = norm
    kinds = {key: [len(np.unique(trace.leaf(a))) for a in made.F.stores if a.name.endswith(key)] for key in ("/q", "/k", "/P", "/o/value", "/h", "_h", "/shares", "/x")}
    return f"{len(np.unique(text))} texts, {capped.mean():.2f} capped, different values: {kinds}"


def main(*seeds):
    ints.Steps = Planes
    for seed in map(int, seeds or range(6)):
        draw, c = np.random.default_rng(seed), class_of(*CASES[seed % len(CASES)])
        member, public, folder = skeleton(c, draw), constants(c), ROOT / f"out/reference_general/{seed}"
        Mask.made.clear(), Menu(c, member, trial=True, plan=False)
        masks = {name: 1 * (np.arange(x.room) < x.live) for name, x in Mask.made.items() if not x.unit}
        sizes = sizes_of(public, Opening(folder, masks))
        drawn = Drawn(public, sizes, draw, folder)
        (folder / "private.json").write_text(json.dumps({"config": {"padding": {}}}))
        opening = Opening(folder, committed(c, member, drawn.words | {"folder": folder}))
        for n in c["lengths"]:
            print(seed, n, sizes, compare(classes.in_room(c, n), member, drawn, opening, sizes, draw, member_of(small(c), opening)), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
