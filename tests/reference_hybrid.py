# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""reference/int_hybrid.py against the calls of the menu's program, whose rules must hold, on made-up members that the commit proof admits.

    python3 tests/reference_hybrid.py [all | CASE[:SEED] ...]
"""

import subprocess
import sys
from collections import Counter
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from class_numbers import small
from functions.ends.layout import batch, layout_bytes
from functions.menu import classes, hybrid, model, ranges
from functions.menu.rules import Menu
from functions.menu.scan_far import counted, curves_of
from functions.super import steps
from functions.super.format import FEATURES, GAIN, LAST, SHORTER, WEIGHTS, layers_of
from plan.check import Trace
from plan.function import axes
from plan.tensors import Tensor, flat, size
from plan.rooms import Mask
from reference import int_hybrid as plain
from reference.member import member, run
from reference.opening import Opening

SIZES = dict(width=256, heads=2, groups=1, queries=4, key_heads=1, latent=128, experts=4, chosen=2, neurons=256, shared=256)
ROOM = dict(cards=2, slots=1, positions=64, layers=3, packed=False)
CASES = {  # the class, its room, the member's sizes and layers, and how wild its numbers are (2: all at their limits, and in line)
    "calm": ("round", {}, {}, "M* NE F", 0),
    "wild": ("round", {}, dict(heads=4, groups=2, key_heads=2, queries=8), "ME NF *", 1),
    "packed": ("round", dict(slots=2, positions=128, packed=True), dict(heads=4, chosen=3), "N* MF", 1),
    "cards": ("rooms", dict(cards=4, positions=128, long=True), dict(heads=4, groups=2, experts=8, chosen=5), "E M*", 1),
    "one": ("round", dict(slots=2), dict(experts=2, chosen=1), "* NE E", 1),
    "broad": ("round", dict(layers=2), dict(width=4096, latent=1024, experts=2), "MF N*", 1),
    "widest": ("round", dict(layers=2), dict(width=8192, latent=1024, experts=2, shared=512), "NE M*", 1),
    "heads": ("round", dict(layers=2), dict(width=512, heads=32, groups=2, queries=112, key_heads=7), "M* N*", 1),
    "picks": ("round", dict(layers=1), dict(experts=24, chosen=24), "F", 1),
    "loud": ("round", {}, dict(width=4096, latent=1024, experts=2, neurons=1024, heads=4, groups=2), "MF NE *", 2),
    "loudest": ("round", dict(layers=2), dict(width=8192, latent=1024, experts=2, neurons=512, shared=2048, heads=16), "E MF", 2),
    "far-loud": ("far", dict(slots=2, chunks=2, layers=2), dict(width=2048, heads=4, groups=2), "M* N*", 2),
    "long": ("rooms", dict(positions=1024, layers=1, long=True), dict(heads=8), "N*", 1),
    "far2": ("far", dict(slots=2, chunks=2), dict(heads=4, groups=2), "M* NE", 0),
    "far2w": ("far", dict(slots=2, chunks=2, positions=128), dict(heads=4, groups=2), "N* M*", 1),
    "far4": ("far", dict(slots=2, chunks=4, positions=128), dict(heads=4, groups=2), "* M* NF", 1),
    "far8": ("far", dict(cards=4, slots=2, chunks=8, layers=1, positions=128), dict(heads=8, groups=4), "M*", 1),
}
VOCAB, USED = 1024, 960
plain.ROWS = 32  # So sums cross from block to block.
MET = Counter()  # how often each limit acted


def settings(name, room, sizes):
    c = {key: x for key, x in classes.listed(name).items() if key not in ("pattern", "lengths")} | ROOM | room
    c |= dict(channels=256, at_once=1, fewer=0, ends=dict(vocabulary=VOCAB, lines=VOCAB, start=VOCAB - 1))
    c |= {"join": c["join"] | {"parts": 1 + (c["positions"] > 64), "own": 2}, "group": 2} if "join" in c else {}
    return c | {"rooms": c["rooms"] | {"latent": sizes["latent"]} | ({"groups": c["cards"]} if "join" in c else {})}


def vector(draw, n, least, most, wild):
    kinds = [np.full(n, least), np.full(n, most), np.zeros(n), draw.integers(least, most + 1, n)]
    kinds.append(kinds[-1] >> draw.integers(0, most.bit_length(), n))
    return np.choose(draw.integers(0 if wild else 4, 2 if wild > 1 else 5, n), kinds).astype(np.int64)


def lines(draw, n, width, least, most, length, wild):
    """Level ones, which meet level inputs, single entries, zeros and noise. None is longer than its length."""
    noise = draw.standard_normal((n, width))
    level, single = np.ones((n, width)), np.eye(width)[draw.integers(width, size=n)] if width < 2**14 else noise
    x = np.choose(draw.choice(4, (n, 1), p=[[0, 0, 0, 1], [0.3, 0.1, 0.05, 0.55], [1, 0, 0, 0]][wild]), [level, single, 0 * noise, noise])
    share = draw.choice([1, 1, 1 / 2, 1 / 16, 1 / 256] if wild else [1 / 2, 1 / 4], (n, 1)) * draw.choice([-1, 1], (n, 1))
    share = draw.choice([-1, 1]) if wild > 1 else share
    x = x * share * np.reshape(length, (-1, 1)) / np.maximum(np.linalg.norm(x, axis=1, keepdims=True), 1e-9)
    return np.clip(np.trunc(x), least, most).astype(np.int64)


def made_up(draw, m, w, wild):
    """A layer's numbers by key."""
    usual = dict.fromkeys("step x bc z q k v router latent shared_up".split(), (m.D, 4096))
    usual |= {"wide_out": (m.group, 8), "out": (m.group, 8), "o": (m.queries, 96), "shared_down": (m.S, 5376)}
    shapes, found = {key: on for _, own in m.declared() for key, on in own.items()}, {}
    for key in sorted(shapes, key=lambda key: key in ("shared_down", "skip")):
        own = "finer_up" if key == "up" and m.views["three_bytes"] else key
        (digits, form, bound, _), n = WEIGHTS[own], size(flat(shapes[key]))
        least, most = (256**digits // 255 * x for x in (-128, 127))
        if key in ("k", "v"):
            form, bound = "length", -least * 64
        if form in ("length", "scaled"):
            width, (on, usually) = size(flat(shapes[key][-1 - (key == "up") :])), usual.get(key, ((), 1))
            length = bound * (usually / size(flat(on))) ** 0.5 / (np.maximum(abs(found[key + "_scale"]), 1e-3) if form == "scaled" else 1)
            length *= 2.0 ** -draw.choice([0] if wild > 1 else [0, 3, 7, 10] if key in (*LAST.values(), "routed_out") else [0, 0, 0, 3])
            x = lines(draw, n // width, width, least, most, length * (1 - 1e-9), wild)
        elif form == "total":
            x = vector(draw, n, -bound, bound, wild).reshape(-1, 4)
            x = np.trunc(x * np.minimum(1, bound / np.maximum(abs(x).sum(1, keepdims=True), 1))).astype(np.int64)
        elif key == "skip":
            top = np.minimum((8 * GAIN.steps[0] - 1) << found["floor"], most)
            x = vector(draw, n, -(2**20), 2**20, wild) * top >> 20
        elif form == "count" or key == "floor":
            x = vector(draw, n, 0, bound, wild)
        else:
            x = vector(draw, n, *((max(least, -bound), min(most, bound)) if form else (least, most)), wild)
        found[key] = x[:1].repeat(8) if key.endswith("_keep") else x
    return found


def planes(x, digits):
    return np.stack([(x.ravel() + 256**k // 255 * 128 >> 8 * k).astype(np.int8) for k in range(digits)])


class Admits:
    """In the place of the commit proof's tools: it tests each fact at once."""

    def __init__(self, trace):
        self.trace, self.F = trace, trace.F

    def values(self, a):
        return self.trace.evaluate(a, a.axes)

    def within(self, a, least, most):
        self.room(a - least, 0), self.room(most - a, 0)

    def room(self, a, most):
        assert self.values(a).min() >= 0, f"not admitted: {a}"

    def size(self, a, most):
        return self.F.public(a.axes, abs(self.values(a)))

    def ordered(self, a):
        return a.axes

    def limbs(self, x, on, count, width):
        bits = self.F.public((limb := axes(limb=count), on), np.array([x >> i & 1 for i in range(count)]))
        bits.limb = limb
        return bits

    def spelled(self, bits, width):
        return (self.F.public(bits.limb, 2 ** np.arange(bits.limb.size)) * bits).sum(bits.limb)


def admitted(menu, trace, views, weights):
    menu.entries, menu.is_on = lambda on: size(flat(on)), lambda unit: int(unit is None)
    for m, w in ((m, w) for own, w in zip(views, weights) for m in own):
        m.once, m.skips_fit = Admits(trace), lambda *x, m=m: x[0] and ranges.HybridRanges.skips_fit(m, *x)
        m.has = lambda kind, m=m: int(bool(m.views[kind]))
        ranges.HybridRanges.state(m, {"floor": None, "skip": None} | w["super"])


def counting(name, **tests):
    step = getattr(plain, name)

    def counted(*given, **numbers):
        MET.update({key.format(**numbers): int(np.sum(test(*given, **numbers))) for key, test in tests.items()})
        return step(*given, **numbers)

    setattr(plain, name, counted)


counting("cut", **{"zero rows": lambda a, *_, **__: ~a.any(1)})
counting("clamp", **{"clamp {bits}": lambda a, cut, bits, **_: abs(a) >> cut + bits > 0})
counting("bent", **{"past {held}": lambda a, cut, held, starts, **_: a >> cut >= starts[-1] + 2**held})
counting("relu2", **{"past 2^{top}": lambda a, top, **_: a >> top - 1 > 0})
counting("curve", **{"ends {point}": lambda a, *_, starts, **__: (a < starts[1]) | (a >= starts[-1])})
counting(
    "doubling",
    **{
        "over 2^{high}": lambda a, point, high, **_: a >> point >= high,
        "under 2^{low}": lambda a, point, low, **_: a >> point < low,
        "just under 2^{low}": lambda a, point, low, **_: (a >> point < low) & (a >> point >= low - 8),
    },
)


class Seen(Menu):
    def ends(self):
        self.own_ends = super().ends()
        return self.own_ends

    def weights(self, layers):
        self.declared = layers, super().weights(layers)
        return self.declared[1]


def requests(draw, c):
    slots, n, spans = c["cards"] * c["slots"], c.get("chunks", 1), c["positions"] // 32
    runs = lambda: draw.integers(USED, size=n * c["positions"]).repeat(draw.choice([1, 1, 9]))[: n * c["positions"] - 5].tolist()
    found = [{"seed": draw.bytes(32).hex(), "temperature": 256, "prompt": [VOCAB - 1, *x[:9]], "reply": x[9:]} for x in (runs() for _ in range(4 * slots))]
    if c["packed"]:
        short = [r | {"reply": r["reply"][: [12, 40, 70, 23][i % 4]]} for i, r in enumerate(found)]
        return sorted(batch(short, slots, spans, 3)[:-1], key=lambda r: r["number"])
    return [r | {"reply": r["reply"][: len(r["reply"]) * (i + 1) // (slots // n)]} for i, r in enumerate(found[: slots // n])]


def rows_of(c, i, request):
    """Where its rows lie among those of all cards and slots."""
    n, rows = c.get("chunks", 1), c["positions"]
    if n > 1:
        return (np.argsort(counted(c["cards"], n).ravel())[i * n :][:n, None] * rows + np.arange(rows)).ravel()
    number, spans = request.get("number", i), rows // 32 if c["packed"] else 1
    slot, card = divmod(number // spans, c["cards"])
    return (card * c["slots"] + slot) * rows + number % spans * 32 + np.arange(rows)


def case(name, seed, folder):
    draw, (family, room, sizes, layers, wild) = np.random.default_rng(seed), CASES[name]
    c, sizes, width = settings(family, room, SIZES | sizes), SIZES | sizes, (SIZES | sizes)["width"]
    gain, start, group = (int(vector(draw, 1, 0, 2**20 - 1, wild)[0]) for _ in range(3))
    gain, start, group = gain >> 13 if wild else 64, (start << 49 | start) >> int(draw.choice([0, 5, 20, 40])), max(group << 13 | group, 2**20)
    own = {"family": "super", "config": sizes | {"pattern": layers.replace(" ", ""), "downs": ""}}
    own |= {"ends": {"used": USED, "stops": [7], "gain": gain, "digits": 2}}
    words = {"start": (width, start), "group": (0, group)}
    assert layers_of(own["config"]["pattern"]) == layers.split()
    with patch.object(classes, "kinds_of", lambda pattern, _: pattern), patch.object(hybrid, "epsilons", lambda _: words):
        Mask.made.clear(), Menu(c | {"families": ["super"]}, own, trial=True, steps=False, plan=False)
        masks = {key: [1] * x.live for key, x in Mask.made.items()}
        menu, model.hybrid.function = Seen(c, own, True, trial=True, plan=False), None
        opening = {}
        for m, w in ((m, w) for views, w in zip(*menu.declared) for m in views):
            opening |= {w["super"][key].name: planes(x, WEIGHTS[key].digits) for key, x in made_up(draw, m, w, wild).items()}
        longest = min(isqrt(4096 * ranges.MOST_LOGIT**2 // (max(gain, 1) ** 2 * FEATURES**2 * width)), 2**22 - 1)
        head = lines(draw, VOCAB, 3 * width, -(2**14), 2**14 - 1, longest, wild) * (np.arange(VOCAB) < USED)[:, None]
        opening["head/lines"], opening["head/unused"] = planes(head, 2), planes(np.arange(VOCAB) >= USED, 1)
        opening["embedding/lines"] = planes(lines(draw, VOCAB, width, *ranges.EMBEDDING, 2**23 * width**0.5 / (1 if wild else 16), wild), 3)
        for key, x in opening.items():
            (folder / key).parent.mkdir(parents=True, exist_ok=True)
            x.tofile(folder / key)
        trace, asked = Trace(menu.F, {}), requests(draw, c)
        if menu.layout:
            first = np.frombuffer(layout_bytes(asked, c["cards"], c["slots"], spans := c["positions"] // 32), "<u4").reshape(c["cards"], -1)
            trace.buffer(menu.layout.first)[:], trace.buffer(menu.layout.depth)[:] = first, np.arange(first.shape[1]) % spans - first
        trace.run(model.call, folder, menu.F.program.header["config"] | {"request_lines": asked})
    admitted(menu, trace, *menu.declared)
    faults = list(trace.faults())

    T, ends, rows = menu.T, menu.own_ends, size(flat(menu.T))
    stores = {a.name: a for a in menu.F.stores}
    taps = [trace.leaf(stores[f"{x}/x"]).reshape(rows, -1) for x in ("start", *(f"layer{i}" for i in range(c["layers"])))]
    capped = sum(trace.evaluate(s.caps, T).ravel() for s in menu.streams if isinstance(s.caps, Tensor)) > 0
    logits = trace.evaluate(ends.logits(stores["head/input"], ends.head["lines"]) - ends.drop, flat((T, ends.V))).reshape(rows, -1) >> 11
    for key, a in stores.items():
        MET["box " + key[-3:]] += int((abs(trace.leaf(a)) > {"/x": 7800}.get(key[-2:], 900)).sum()) if key.endswith(("/x", "latent/out")) else 0
    for t in menu.F.tables:
        field = lambda x: trace.planes(t)[list(t.fields[x])]
        MET.update({"jump 1": int(field("jump_marker")[0].sum()), "jump 2": int(field("jump_marker")[1].sum()), "forced": int(field("forced").sum())} if "forced" in t.fields else {})
        MET.update({"dead": int(field("dead").sum()), "lowered": int(field("hot")[1:].sum())} if "dead" in t.fields else {})
    opening = Opening(folder, masks | {"model/gain": gain, "model/super/start_epsilon": start, "model/super/group_epsilon": group})
    filled = member(small(c, ("used_tokens = private", f"used_tokens = {USED}")), opening)
    for wrong in ("high | low", "high" if "N" in layers else "low"), (f"uint(11), bytes = {2 if 'E' in layers else 3}", "uint(11), bytes = 4"), ("private d_shared <= 8192 step 256", "d_shared = 768"):
        try:
            faults += [f"it fits {wrong}"] * bool(member(small(c, wrong), opening) and {*"MN"} & {*layers} and {*"EF"} & {*layers})
        except ValueError:
            pass
    for i, request in enumerate(asked):
        tokens = request["prompt"] + request["reply"]
        at = rows_of(c, i, request)[: len(tokens)]
        found = run(filled, tokens)
        pairs = [*zip(found.taps, taps, strict=True), (found.logits(range(len(tokens))), logits), (found.capped, capped)]
        for k, (a, b) in enumerate(pairs):
            if len(wrong := np.argwhere(a != b[at])):
                faults.append(f"request {i}, value {k}: {len(wrong)} entries differ, first at {wrong[0]}")
    spread = [len(np.unique(x)) for x in taps]
    print(name, seed, f"{len(asked)} requests, {capped.sum()} of {rows} rows capped, values in taps {spread}:", "; ".join(faults) or "equal", dict(+MET), flush=True)
    return not faults


def long_walk(name, n, heads=64):
    """The walk alone, as the rules fill it, on texts that no toy reaches. All words must fit their fields."""
    draw, (finer, more) = np.random.default_rng(n), (4, 1) if name == "far" else (0, 0)
    words = dict(step_scale=(-31, 31), step_bias=(-8421504, 8355711), rate=(-8421504, 8355711), floor=(0, 9))
    words = {key: vector(draw, heads, *x, 1) for key, x in words.items()}
    words["rate"][: heads // 2] = -8421504
    sums = vector(draw, heads, -8355711, 8355711, 1) + (draw.integers(-(2**22), 2**22, (n, heads)) >> draw.integers(0, 23, heads))
    sums, of = sums.clip(-8355711, 8355711), np.take(SHORTER.exponents, draw.integers(0, [1, 4, 48, 48], (2, n, heads // 4, 4)).reshape(2, n, -1))
    of[0, :, ::3] = SHORTER.exponents[-1]
    bucket, near, far, gain = plain.walk(words["step_scale"] * sums + words["step_bias"], words["rate"], words["floor"], *of, finer)
    laid = lambda a: np.moveaxis(np.broadcast_to(a, (n, heads)).reshape(1, 1, -1, 32, heads), 3, 4).astype(object)
    given = words["step_scale"] * sums + words["step_bias"], 16 * words["rate"], of[0] + (44 << 22), of[1] - (22 << 22), words["floor"]
    s = steps.walk(*map(laid, given), laid(np.arange(n)[:, None] == 0), **curves_of({"lower": 1} if more else {}))
    s = {key: np.moveaxis(x, 4, 3).reshape(n, heads) for key, x in s.items()}
    total = s["kept_total"] + s["lost_total"]
    old = np.r_[0 * total[:1], total[:-1] - steps.RAISED] >> 8 * (s["jump"] > 0)
    assert (bucket == s["jump"].cumsum(0)).all() and (gain == s["gain"]).all()
    assert all((a == (total - steps.RAISED >> k - finer) - (old >> k - finer)).all() for a, k in ((near, 17), (far, 25)))
    assert 0 <= s["depth"].min() and s["depth"].max() < 2 ** (32 + more) and s["jump"].max() < 18 and total.max() < 2**39 and near.max() < 2 ** (18 + finer)
    print(name, n, "rows: equal; deepest", s["depth"].max() / 2**26, "forced", s["forced"].sum(), "oldest", s["kept_age"].max())


if __name__ == "__main__":
    sys.argv[1:] or (long_walk("rooms", 8192), long_walk("far", 16384))
    if "all" in sys.argv:  # each in a process of its own, for memory
        sys.exit(any([subprocess.run([sys.executable, __file__, name]).returncode for name in CASES]))
    good = True
    for name, _, seed in (x.partition(":") for x in sys.argv[1:] or ["calm", "wild", "packed", "far2w"]):
        with TemporaryDirectory() as folder:
            good &= case(name, int(seed or 0), Path(folder))
    sys.exit(not good)
