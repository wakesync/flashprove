# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Words that keep a class's rules and a spec's public numbers with matrices of zeros, if any words do (spec/COMPILER.md, section 2)."""

from functools import partial
from itertools import product
from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ints.frame import curve_planes
from functions.ints.known import Misfit
from functions.ints.rules import Llama
from functions.ints.settings import CARRY_BITS, GATE_SCALES, GROUP, HEAD, ONES, SHARE_SHIFT, Steps, bits_for, stream_code, weight_bits
from functions.ints.wide import FINER, NORMED
from functions.menu import angles, classes
from functions.menu.held import Held, Values
from functions.menu.least import LAST
from functions.menu.narrowed import Narrowed, among_weights, parted
from functions.menu.ranges import EMBEDDING

root = lambda x: isqrt(x - 1) + 1 if x else 0
up = lambda a, b: -(-a // b)


def pins(known):
    """By place, the entries."""
    return {key[4:]: parted(*x)[1] for key, x in known.items() if key.startswith("pin/")}


class Words(dict):
    def __init__(self, known):
        self.pins, self.at = pins(known), ""

    def put(self, key, x, *shape):
        """The pinned value, or this one."""
        x = np.resize(np.array(self.pins.get(self.at + key, x), object), shape)
        self[self.at + key] = x = x if shape else x[()]
        return x


def turns(c, w):
    """The longest turn of the table. A free one is 0."""
    w.at, pairs = "model/ints/", HEAD // 2
    z, first = w.put("turn", 0, pairs, 2), w.put("amplitude", "model/ints/turn" in w.pins and 1 << angles.SPAN + angles.LEAST, pairs)
    on = (z * z).sum(1) > 4 ** (angles.TURN - 1)
    for name, both in angles.followed(z.T, on.astype(object) << angles.TURN, first, classes.longest(c)).items():
        w |= {w.at + f"{name}_{part}".removeprefix("table_"): x for part, x in zip(("cos", "sin"), both)}
    return root(int((w[w.at + "cos"] ** 2 + w[w.at + "sin"] ** 2).max()))


def norm(w, own, name, numbers, length):
    eps = w.put(name + "_eps", (numbers["target"] >> own["limits"]["start/" * w.at.startswith("start") + name + "/scale/m"]) ** 2)
    floor = w.put(name + "_floor", 0) if "wide" in w.at else 0
    if name == "outer":
        w.put("gain", 0), w.put("longest", max(isqrt(length**2 + eps) + 1, floor))


def curves(w, own, name, half):
    """The most of each group's curve."""
    steps, n = Steps(half["stages"]), len(half["groups"])
    left = bits_for(own["limits"][name + "reach"] - sum(steps.weights))
    gates = w.put(name + "gates", GATE_SCALES // (w.put(name + "times", GATE_SCALES - 1, n) + 1), n)
    low = (silu := w.put(name + "silu", 0, n, 3, left + 2 + len(steps.weights)))[:, :, 1 : left + 1]
    grain = w.put(name + "grain", [min([(1 << i) // x for i, x in enumerate(a) if x > 0], default=2**21) or 1 for a in low[:, 0]], n)
    slope = w.put(name + "half_silu", [next((y // x for x, y in zip(a, v) if x), 0) for a, _, v in low], n)
    far = w.put(name + "farthest", np.maximum(gates * own["sum"] - int(steps.starts[-1]), 0) // grain, n)
    planes, last = curve_planes(steps, left)
    a, b, v = np.einsum("gfp,xp->fgx", silu.astype(np.int64), planes.reshape(last.size, -1)).astype(object)
    return w.put(name + "curve", abs(a * b + v + last.ravel() * (b + slope[:, None]) * far[:, None]).max(1), n)


def average(c, w, own, layer, heads):
    plain = SimpleNamespace(name="", by_heads=lambda _: True)
    plain.place_cells = partial(Llama.place_cells, plain)
    *_, top, power = Llama.place_exp(plain, layer["exp"], own["limits"]["score"])
    o = w.put("o", classes.LEAST_M * classes.longest(c) * top * ("finer" in c), heads)
    return w.put("peak", (o.max() + classes.longest(c) * power // 2 >> layer["o"]["shift"] - layer["v"]["bits"] + 1) + 1)


def integers(c, w, own, layer, before, shape, wide, turn):
    heads, most, bits = shape["queries"] * shape["key_heads"], own["sum"], partial(weight_bits, settings=own, layer={})
    w.put("often", up(most**2, w.put("cap", stream_code(own).cap(before, shape["width"], most))))
    for key, x in dict(inner_cap=0, boost=0, root=turn if layer["rotary"] else 1).items():
        w.put(key, x)
    for x, n in ("q", heads), ("k", shape["key_heads"]):
        w.put(x, 0, n, HEAD // 2), w.put(x + "_reach", 0, n), w.put(x + "_length", isqrt(HEAD), n)
    added = (wide << bits("o") - 1) * HEAD * heads * w.put("weight", 0) * average(c, w, own, layer, heads)
    middle = w.put("middle", ((before["target"] >> before["shift"] - 1) + 2 * wide << CARRY_BITS) + added)
    update, shift = 0, max(half["shift"] for half in own["layers"][0]["halves"])
    for half, name in zip(layer["halves"], ("", "routed_")):
        curve = curves(w, own, name, half)
        update += (w.put(name + "counts", 0, len(curve)) * (curve * most + (1 << half["shift"]))).sum() << shift - half["shift"]
    return middle, w.put("end", w.put("keep", 0) * middle + up((wide * GROUP << bits("down") - 1) * update, 1 << shift))


def general(c, w, own, layer, before, shape, wide, window):
    heads, more, start, code = shape["key_heads"], layer["more"], own["start"], stream_code(own)
    length = (start["target"] >> start["shift"] + 3) + isqrt(shape["width"]) // 2 + 2
    still = int(more["angles"] < 0)
    singles = dict(often=up(length**2 + shape["width"] * code.strays + 32 * ONES**2, code.half**2), head_sum=2**22, root=still, still=still)
    singles |= dict(heads_root=root(HEAD * heads), dense_root=root(GROUP * len(layer["halves"][0]["groups"])))
    for key, x in (singles | dict.fromkeys("cap inner_cap aside o_line second_o_line down_line routed_down_line".split(), 0)).items():
        w.put(key, x)
    w.put("pick", 1 * (np.arange(2) == more["angles"]), 2)
    for x in NORMED:
        target = w.put(x + "_target", 0)
        factor = w.put(x + "_factor", max(target // (w.put(x + "_root", isqrt(w.put(x + "_eps", 0))) + 1), w.put("plain_" + x, 0)))
        if x in "qk":
            scale = np.tile(w.put(x, 0, heads, HEAD // 2), 2)
            squared = w.put(x + "_squared", scale.any(1) * int("weights" in more["norms"][x] and factor > 1 << FINER), heads)
            weights = w.put(x + "_weights", 4**10 * np.repeat(squared, HEAD), heads, HEAD)
            itself = w.put(x + "_together", np.diag(squared), heads, heads).diagonal()
            least = w.put(x + "_least", [isqrt(y << 2 * FINER) for y in (itself[:, None] * weights).flat], heads, HEAD)
            over = lambda y: up(y * target, np.maximum(least, 1)).max(1)
            w.put(x + "_most", np.where(squared, over(1 << FINER), scale.any(1) * (2**22 << FINER)), heads)
            reach = w.put(x + "_reach", squared * np.maximum(over(scale), 2**12), heads)
            w.put(x + "_length", (reach * still >> layer[x]["shift"] - FINER) + isqrt(HEAD), heads)
    w.put("join", 0, heads, 2)
    apart = np.add.outer(np.arange(-32, classes.longest(c) - 32, 32), np.arange(64))
    lost = w.put("far_most", angles.loss(own["limits"]["score"], layer["exp"]["low"]) * bool(window))
    w.put("far", lost * (apart >= window), *apart.shape)
    average(c, w, own, layer, heads)
    w.put("loudest", 0)
    for half, name in zip(layer["halves"], ("", "routed_")):
        peaks = w.put(name + "peaks", (curves(w, own, name, half) * own["sum"] >> half["shift"]) + 1, n := len(half["groups"]))
        loud = w.put(name + "loudness", 0, n)
        w.put("loudest" if name else "h_length", root(GROUP * (((loud if name else 1) * peaks) ** 2).sum()))
    if layer["router"]:
        ranks = c["rooms"]["ranks"]
        rule = w.put("rule", np.repeat(np.arange(8) == 3, ranks) * 1, 8, ranks)
        w.put("bias", 0, shape["experts"]), w.put("lift", 0)
        w.put("flat", int(not (w.put("by_sigmoid", 0) + w.put("bonus", 0, shape["experts"]).sum())))
        scores = ((rule[0] + rule[1] * s + rule[2] * p, p) for s, p in product((0, 2**11), (0, 2**23)))
        near = rule[4] + rule[6] * (np.arange(ranks) < 2)
        w.put("largest", np.max([up(x << SHARE_SHIFT, np.maximum(rule[3] + near * p + rule[5] * x, 1)) for x, p in scores], 0), ranks)
    middle = w.put("middle", (before["target"] >> before["shift"] - 1) + wide << CARRY_BITS)
    return middle, w.put("end", w.put("keep", 0) * middle)


def words(c, model, known):
    """By name, the live entries, with those that are pinned."""
    w, name = Words(known), model["family"]
    w |= {"model/head_cap": 0} | {key: x[0] for key, x in w.pins.items() if key.startswith(("model/gain", "model/super"))}
    if name == "super":
        return w
    own, shape = c[name], model["settings"]["shape"]
    w["model/wide"] = wide = root(shape["width"])
    if name == "ints":
        w["model/turn"] = turns(c, w)
    else:
        w |= {f"model/wide/{x}": None for x in "cos sin root".split()} | {f"model/wide/{x}_{y}": None for x in angles.BITS for y in ("cos", "sin")}
        w.at, n = "", shape["width"] // c["channels"]
        w.put(LAST, 1 * (np.arange(n) == known.get(LAST, 0)), n)
    w.at, before = f"start/{name}/", own["start"]
    norm(w, own, "outer", before, wide * -EMBEDDING[0])
    for i, layer in enumerate(model["settings"]["layers"]):
        w.at = f"layer{i}/{name}/"
        more = w["model/turn"] if name == "ints" else known.get(w.at + "far", 0)
        for key, length in zip(("inner", "outer"), (integers if name == "ints" else general)(c, w, own, layer, before, shape, wide, more)):
            norm(w, own, key, layer[key], length)
        before = layer["outer"]
    return w


class Tried(Held):
    """The facts on words alone."""

    DIGITS = False

    def __init__(self, c, model, known):
        self.given, used = words(c, model, known), known.get("tokens/model/head")
        small = {key: x for key, x in self.given.pins.items() if among_weights(key)}
        super().__init__(c, model | {"small": small, "ends": model["ends"] | ({"used": used[1][0]} if used else {})}, None)

    def told(self, name, on, data, limits):
        return super().told(name, on, self.given.get(name, data), limits)

    def schedule(self):
        ends, self.once = self.ends(), Values(self.F, None)
        self.once.reads, self.settings = False, self.settings | {"held_digits": self.DIGITS}
        for family in self.families.values():
            family.once = self.once
        self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
        layers = [self.layer(i) for i in range(self.settings["layers"])]
        Narrowed(self, layers, strict=True)
        self.state_model(ends)
        for m in (m for m in self.owners if m.lives and getattr(m, "steps", None)):
            angles.state(m)
        for i, w in enumerate(self.weights(layers)):
            self.once.name = f"layer {i}"
            for m in (m for m in layers[i] if m.lives):
                m.state(w[m.family])


def fault(c, model, known):
    """Why the public numbers have no member in these sizes, or nothing."""
    try:
        pins(known) and Tried(c, model, known)
    except (Misfit, AssertionError) as why:
        return str(why)
