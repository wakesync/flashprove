# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""reference/int_transformer.py against planned programs whose rules all hold, on made-up weights that the commit programs admit.

    python3 tests/reference_transformer.py [CASE ...]
"""

import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests"), str(ROOT / "tests/long")
import ints
from class_numbers import constants, small
import reference_general as drawing
from functions.ends import model as ends_calls
from functions.ends.layout import batch, layout_bytes
from functions.ends.limits import Limits
from functions.ends.model import as_logits, placed
from functions.ints import model as calls, ranges
from functions.ints.cells import with_cells
from functions.ints.rules import Llama
from functions.ints.settings import CODES, GROUP, HEAD, fine_head, head_cap, head_squares, holds, inner_code, least_reach
from functions.ints.settings import save, shorten_columns, stream_code, weight_bits, weight_digits, weight_shapes
from functions.ints.small import SmallLlama
from functions.menu import angles, classes, model as menu_calls
from functions.menu.deal import chunks_of
from functions.menu.far import Reaching
from functions.menu.held import Values
from functions.menu.integer import Integer
from functions.menu.ranges import IntegerRanges
from functions.menu.rules import Menu
from plan.check import Trace
from plan.equation import SHORT
from plan.rooms import Mask
from plan.tensors import tensor
from reference import held, int_transformer as plain
from reference.member import member as member_of, run as passed
from reference.opening import Opening
from statement import fitted, spec, specified


def traced(F, call, folder, config, probes, layout=None):
    """All rules hold. Returns by request the probes' inputs, the logits' sums, and the rows with caps and clamps."""
    trace, logits, T, c = Trace(F, {}), {}, probes[0][0].axes[:-1], config

    def watched(name, args, bufs, config):
        call(name, args, bufs, config)
        if name in ("ends_logits", "ends_wide_logits"):
            logits[args["first"] * args["rows"]] = as_logits(args, bufs["logits"]).reshape(c["cards"], -1, args["lines"]).copy()

    if layout:
        first = np.frombuffer(layout_bytes(c["request_lines"], c["cards"], c["slots"], c["positions"] // 32), "<u4").reshape(c["cards"], -1)
        trace.buffer(layout.first)[:], trace.buffer(layout.depth)[:] = first, np.arange(first.shape[1]) % (c["positions"] // 32) - first
    trace.run(watched, folder, config)
    faults = [x for x in trace.faults() if not x.startswith("the digits of")]  # These are a prover's buffers.
    assert not faults, "\n".join(faults)
    T, rows = F.ends_T, lambda x: np.reshape(x, (c["cards"], c["slots"], c["positions"], -1))
    counter = SimpleNamespace(guard=SimpleNamespace(F=F, T=T), terms=0)
    marks = sum((Limits.marks(counter, t) for t in F.tables if t.limits), tensor(0))
    caps = sum((x for _, x in probes), tensor(0))
    return (
        [rows(trace.leaf(x)) for x, _ in probes],
        rows(np.concatenate([logits[i] for i in sorted(logits)], 1)),
        *(rows(trace.evaluate(x, T))[..., 0] != 0 for x in (caps, marks)),
    )


def compare(found, requests, where, lowered, shift, m):
    taps, logits, caps, marks = found
    seen = np.zeros(2, int)
    for i, request in enumerate(requests):
        tokens = request["prompt"] + request["reply"][:-1]
        run, at = passed(m, tokens), lambda x: where(x, i, request)[: len(tokens)]
        assert len(taps) == len(run.taps)
        for j, (a, b) in enumerate(zip(taps, run.taps)):
            assert (at(a) == b).all(), f"request {i}, place {j}, rows {np.unique(np.nonzero(at(a) != b)[0])[:9]}"
        assert (at(logits)[:, : len(lowered)] - lowered >> shift == run.logits(np.arange(len(tokens)))).all(), "logits"
        assert (at(caps) == run.capped).all() and (at(marks) == run.clamped).all(), "flags"
        seen += run.capped.sum(), run.clamped.sum()
    print("equal on", len(requests), "requests; rows capped and clamped:", *seen)


def in_slots(config):
    def where(x, i, request):
        args = dict(first=0, slots=config["slots"], rows=config["positions"], spans=config["positions"] // 32 if "number" in request else 1)
        [(card, slot, rows, _)] = placed(args, {"request_lines": [request | {"number": request.get("number", i)}]}, config["cards"])
        return x[card, slot, rows]

    return where


# One architecture


def wild(kind, dims, bits):
    """Random or extreme numbers."""
    least, most = -(2 ** (bits - 1)), min(2 ** (bits - 1) - 1, holds((bits + 7) // 8))
    return draw.integers(least, most + 1, dims) if kind == "random" else draw.choice([least, most, 0], dims)


def straightened(code, lines, bars):
    lines = lines.reshape(-1, code.features, lines.shape[-1] // code.features).copy()
    for times, most in bars.items():
        while (off := ((np.array(times) @ code.across @ lines) ** 2).sum(1) > most * lines.shape[-1]).any():
            lines[off] = np.trunc(lines[off] * 0.9)
    return lines


def along(code, kind, dims):
    """Bytes near the code's line, where long lines are admitted, and some off it."""
    n = dims[-1] // code.features
    main = np.einsum("if,...in->...fn", code.along / abs(code.along).max(), wild(kind, (*dims[:-1], code.inputs, n), 8))
    return (np.rint(main / code.inputs) + draw.integers(-3, 4, main.shape)).clip(-128, 127).astype(int).reshape(dims)


def write_wild(folder, s, kind, bars=True):
    width, norms = s["shape"]["width"], [s["start"], *(x["outer"] for x in s["layers"])]

    def coded(code, dims, norm, bound, looser=1):
        w = along(code, kind, dims).reshape(-1, dims[-1])
        w = straightened(code, w, {x: looser * y for x, y in ranges.STRAIGHT[code].items()}) if bars else w
        return code.shorten(w.reshape(-1, dims[-1]), code.cap(norm, width, bound)).reshape(dims)

    def short(w, cap):
        return shorten_columns(w[..., None, :].swapaxes(-1, -2)[..., 0].swapaxes(-1, -2), isqrt(cap)).swapaxes(-1, -2)

    for i, (layer, norm) in enumerate(zip(s["layers"], norms)):
        w = {}
        for key, dims in weight_shapes(s["shape"], layer, code := stream_code(s)).items():
            w[key] = wild(kind, dims, weight_bits(key, s, layer))
            if key.endswith(("gate", "up")):
                w[key] = coded(inner_code(layer), dims, layer["inner"], s["sum"])
            elif key in ("q", "k", "v"):
                w[key] = coded(code, dims, norm, s["sum"])
        if "reach" in layer["q"]:
            cap = code.cap(norm, width, s["sum"])
            w["q"], _ = code.shorten_heads(w["q"], 0, layer["q"], cap, s["sum"])
            w["k"], w["first_k"] = code.shorten_heads(w["k"], w["first_k"], layer["k"], cap, s["sum"])
        for key, x in w.items():
            save(folder / f"layer{i}/{key}", np.asarray(x, np.int64), weight_digits(key, s, layer))
    rows = wild(kind, (1280, width), 23) >> draw.integers(0, 23, (1280, 1))
    save(folder / "embedding/lines", rows, 3)
    used = s["words"].get("used", 1248)
    if fine_head(s):
        head = short(wild(kind, (used, width), 15), min(head_cap(norms[-1], width, s["logit"]), s.get("head_cap", 2**62)))
    else:
        head = coded(code, (used, width * code.features // code.inputs), norms[-1], s["logit"], ranges.LOOSER)
    save(folder / "head/lines", np.pad(head, [(0, 1280 - used), (0, 0)]), weight_digits("head", s))


def shaken(s):
    """Other public numbers, as far as the planner takes them."""
    for layer in s["layers"]:
        layer["keep"], layer["o"]["weight"] = map(int, draw.integers(1, 4, 2))
        for norm in layer["inner"], layer["outer"]:
            norm["eps"] = int(draw.choice([0, 1, 10**6]))
        layer["outer"]["gain"] = int(layer["outer"]["gain"] * draw.choice([0, 1, 2**6]))
    s["start"]["gain"] *= 2**5
    s["words"]["used"] = 1200
    return s


def admitted(s, folder, cards):
    def facts(F):
        own = Values(F, folder)
        own.reads, own.prove, own.member, F.fetch, F.wait = True, lambda: None, None, *[lambda *_: None] * 2
        return own

    (folder / "private.json").write_text('{"config": {"padding": {}}}')
    with patch.object(ranges, "Once", facts):
        ranges.Ranges(s, cards, 1, 32, plan=False, toy=True)


def made_up(name, layers):
    s = ints.made_up_settings(ints.SIZES["small"][0], layers)
    s = ints.refine(s) if name == "fine" else s
    for layer in s["layers"]:
        layer["q"].pop("boost", None)
        for k, group in enumerate(x for half in layer["halves"] for x in half["groups"] if name == "lean"):
            group |= dict(line=group["line"] + [k % 2, 9, 5, -2, 1, 1], lift=[40 * x for x in group["lift"]])
            [x.update(unsigned=1, top=2) for x in (s["start"], layer["inner"], layer["outer"])]
    return s


def opened(s, folder):
    text, files = fitted.written(s)
    return member_of(specified.with_files(spec.read(text), {spec.hashed(x): x for x in files.values()}), Opening(folder))


def public(name, kind, folder):
    shape, long = ints.SIZES["small"][0], name.startswith("long")
    s = made_up(name, 4 - 2 * long)
    s = with_cells(s, bent=name == "fine") if name in ("cells", "fine") else s
    plans = [(Llama, 2, 2, 64, False), (SmallLlama, 1, 2, 128, True), (SmallLlama, 4, 1, 128, False)]
    if long:
        import whole

        chunk, keys = (384, 128) if name == "long" else (512, 0)
        _, s = whole.write(folder, shape, 2, 1024, 2, chunk, keys=keys, live=22, finer=7)
        plans = [(whole.SmallWhole, 2, 1, chunk, False), (whole.SmallWhole, 1, 1, 3 * chunk, False), (SmallLlama, 1, 1, chunk, False)]
    s = shaken(s) if kind else s
    ints.write_weights(folder, s, 4, 1536)
    write_wild(folder, s, kind) if kind else None
    kind and admitted(s, folder, 2)
    texts = [*map(json.loads, open(folder / "requests"))]
    for made, cards, slots, positions, packed in plans:
        probes, spread = [], made.__name__ == "SmallWhole"
        n = positions * (cards if spread else 1) - (long and not spread)
        requests = [x | {"reply": x["reply"][: n - 8]} for x in texts[: slots * (1 if spread else cards)]]
        if packed:
            short = [texts[i % 4] | {"reply": texts[i]["reply"][: [12, 40, 70, 23][i]]} for i in range(4)]
            requests = sorted(batch(short, cards * slots, positions // 32, 0)[:-1], key=lambda x: x["number"])
        more = dict(group=4, **whole.rooms(slots, 4 // cards, keys or chunk, 12) | SHORT) if spread else dict(packed=packed)
        with patch.object(Llama, "hash_stream", lambda m, stream, guard, capped=0, closing=None: (probes.append((stream.x, capped)), m.hash(*stream.hashed))):
            m = made(s, cards, slots, positions, plan=False, toy=True, **more)
        m.F.ends_T, config = m.T, m.F.program.header["config"] | {"request_lines": requests}
        found = traced(m.F, calls.call, folder, config, probes, m.packing)
        where = (lambda x, i, _: x[:, i].reshape(-1, *x.shape[3:])) if spread else in_slots(config)
        found[1][..., s["words"].get("used", 1248) :] = 0  # The commit program shows that these lines are 0.
        lowered = 2 ** ((2 * s["logit"] + (32 << s["unit"])).bit_length() - 1) * (np.arange(1248) >= s["words"].get("used", 1248))
        compare(found, requests, where, lowered, s["unit"] - 10, opened(s, folder))


# Classes, with the listed formats in small rooms

CLASSES = dict(  # cards, and for each key its slots, positions and whether slots are shared, or chunks
    round=(2, [(2, 64, True)]),
    rooms=(4, [(2, 128, False), (2, 64, True)]),
    far=(2, [(2, 128, 2), (2, 128, 4)]),
)
up, root = drawing.up, drawing.root


def class_of(name):
    cards, keys = CLASSES[name]
    c = {key: x for key, x in classes.listed(name).items() if key not in ("pattern", "lengths", "room", "fewer", *classes.BY_ROOM)}
    c |= drawing.SMALL | dict(families=["ints"], layers=4, cards=cards, fixed=64, channels=256) | ({"group": 2} if name == "far" else {})
    c["rooms"] = c["rooms"] | dict(width=768, queries=3, key_heads=8, experts=8 * cards, dense=512, neurons=256)
    far = lambda n, x: dict(packed=False, length=n * x, chunks=x, without=["wide"]) if name == "far" else dict(packed=x)
    rooms = {str(n * x if name == "far" else n): dict(slots=slots, positions=n, at_once=2, **far(n, x)) for slots, n, x in keys}
    return classes.in_room(c | dict(lengths=rooms), max(rooms, key=int))


def skeleton(c, full):
    sizes = dict(width=[256, 512, 768], queries=[1, 2, 3], key_heads=[4, 8], neurons=[128, 256], experts=[4 * c["cards"], 8 * c["cards"]])
    shape, layers = {key: int(draw.choice(x)) for key, x in sizes.items()}, []
    for i in range(4 if full else draw.integers(2, 5)):
        made = classes.unfitted(c, shape | {"dense": (n := int(draw.choice([128, 256, 512])))}, [0, 1])
        alone, both = made["settings"]["layers"]
        layers.append((both | {"halves": alone["halves"] + both["halves"][1:]} if draw.integers(2) else alone) | {"rotary": bool(draw.integers(2))})
    made["settings"] |= {"layers": layers}
    return classes.with_heat(c, made, [i % 2 == 1 or draw.random() < 0.2 for i in range(len(layers))]) if "join" in c else made


def committed(c, opening):
    """Sizes and layers by the masks."""
    live, neurons = opening.live, lambda mask: GROUP * int(np.prod(held.parts(opening, mask)))
    kv, chunk = 4 * live("head0"), c["longest"] * ("join" in c)
    late = chunk and np.ptp(opening.word("model/ints/warm")) and [0.1, chunk, 1]

    def layer(at):
        turns = opening.word(at + "/ints/turns")
        return dict(
            pos="private" if turns else None,
            chunk=chunk and chunk * (1 - live(at + "/ints/far")),
            late=None if turns else late or None,
            hidden=neurons(at + "/dense"),
            expert=neurons("routed0") * live(at + "/ints/experts"),
        )

    return dict(
        d_model=c["channels"] * live("d0"),
        heads=kv * live("query"),
        kv_heads=kv,
        vocab=c["ends"]["vocabulary"],
        experts=4 * c["budgets"]["cards"] * live("expert0"),
        layers=[layer(f"layer{i}") for i in range(c["layers"]) if live(f"layer{i}/ints/block")],
    )


class Drawn(drawing.Drawn):
    def __init__(self, c, sizes, folder, masks):
        self.c, self.sizes, self.draw, self.folder, self.words, self.masks = c, sizes, draw, folder, {}, masks
        self.quiet = sizes["quiet"]
        self.own, self.longest, self.width = c["ints"], c["longest"], sizes["d_model"]
        self.layer, self.limits, self.sum = self.own["layer"], self.own["limits"], self.own["sum"]
        self.wide, self.half_root = root(self.width), up(root(self.width + 1), 2) - 1
        self.first, self.power = plain.C["exp16"][0], max(plain.C["exp16"])
        self.ends()
        for i, on in enumerate(sizes["layers"]):
            self.name = f"layer{i}/ints/"
            self.block(on, self.layer["outer"] if i else self.own["start"], masks(f"layer{i}/dense"))

    def norm(self, name, norm, length):
        least, most = (norm["target"] >> self.limit(name + "/scale/m")) ** 2, 2 ** self.limit(name + "/length/root") - 1
        eps = min(max(self.number(90) * int(draw.integers(2)), least), most**2 - (length := int(length)) ** 2 - 1)
        last = self.quiet and (self.name, name) == ("layer3/ints/", "outer")  # There the cap acts alone.
        self.put(**{name + "_eps": (eps := 2**88 if last else eps)})
        if name == "outer":
            longest, gain = root(length**2 + eps + 1), 2**44 - 1 if last else self.number(44) >> 40 * self.quiet
            self.put(longest=longest, gain=min(gain, ((2 ** self.limit("outer/scale/over") - 1 << 32) - 1) // longest))

    def ends(self):
        c = self.c
        self.name, (low, high) = "", c["ends"]["embedding"]
        lines = self.keep("embedding/lines", 24, self.matrix("embedding/lines", 24, c["ends"]["lines"], self.width).clip(low, high))
        unused = self.keep("head/unused", 8, 1 * (draw.random(len(lines)) < 0.2) * (np.arange(len(lines)) > 9))
        outer, gain = self.layer["outer"], int(draw.choice([0, 1, 3, 127]))
        length = (outer["target"] >> outer["shift"] + 2) + self.wide + 1
        cap = min(c["ends"]["most_logit"] ** 2 // (max(gain, 1) * length) ** 2, 2**44 - 1)
        head = self.matrix("head/lines", 15, len(lines), self.width) * (1 - unused[:, None])
        self.keep("head/lines", 15, shorten_columns(head.T, isqrt(cap)).T)
        b, turn = (draw.random(64) < 0.9).astype(object), draw.uniform(0, 2 * np.pi, 64)
        z = [np.frompyfunc(int, 1, 1)(f(turn) * 2.0**46) * b for f in (np.cos, np.sin)]
        within, spans = [(b << 46, 0 * b)], [(draw.integers(2**40, 2 ** draw.integers(41, 45, 64) - 2**33).astype(object), 0 * b)]
        for _ in range(32):
            within.append(angles.cut(angles.times(within[-1], z), 46))
        step = within.pop()
        for _ in range(self.longest // 32 - 1):
            spans.append(angles.cut(angles.times(spans[-1], step), 46))
        B, A = (np.array(x).swapaxes(0, 1) for x in (within, spans))
        table = angles.cut(angles.times(A[:, :, None], B[:, None]), 77)
        assert (plain.recurrence(np.transpose(z), spans[0][0], self.longest) == np.reshape(table, (2, -1, 64))).all()
        self.turn, self.name = root(int((table[0] ** 2 + table[1] ** 2).max())), "model/"
        self.put(gain=gain, wide=self.wide, half_root=self.half_root, turn=self.turn, head_cap=cap)
        self.name = "model/ints/"
        for i, part in enumerate(("cos", "sin")):
            self.put(**{part: table[i], "within_" + part: B[i], "step_" + part: step[i], "span_" + part: A[i]})
        if "join" in c:
            self.put(heats=(heats := self.sizes["heats"]), warm=np.array(c["join"]["warmth"]) if heats else np.full(32, 2**11))
        self.name = "start/ints/"
        self.norm("outer", self.own["start"], -low * self.wide)

    def block(self, on, before, dense):
        layer, wide, width, kv, H = self.layer, self.wide, self.width, self.sizes["kv_heads"], self.sizes["heads"]
        codes = CODES[self.own["code"]], CODES[layer["inner"]["code"]]
        cap, inner_cap = (
            (self.sum * code.half) ** 2 // (((norm["target"] >> norm["shift"] + 3) + self.half_root + 2) ** 2 + width * code.strays)
            for code, norm in zip(codes, (before, layer["inner"]))
        )
        often, turn, lengths = up(self.sum**2, cap), self.turn if on["pos"] else 1, []
        heat = self.c["join"]["warmest"] if "join" in self.c and not on["pos"] else 0
        lines = {key: self.coded(key, codes[0], n * HEAD, cap) for key, n in dict(q=H, k=kv, v=kv).items()}
        first, _ = (self.matrix("first_" + key, 23, kv, HEAD) for key in "kv")
        for key, n in dict(q=H, k=kv).items():
            shift, warm = layer[key]["shift"], heat * (key == "q")
            most = ((2**15 - 130 << shift) - 1) // (turn * (isqrt(2 * max(self.sum, 2**22) ** 2) + 1) + 1)
            most = min(most, ((2**15 - 130 << shift + 11) - 1) // (max(warm, 1) * (self.sum + 1)), 2**16 - 1)
            scale = np.minimum(self.number(16, (n, 64)), most)
            y = (codes[0].gauge @ lines[key].astype(float)).reshape(n, HEAD, -1)
            while True:
                reach = least_reach(head_squares((y @ y.swapaxes(1, 2)).astype(np.int64), often, scale, first if key == "k" else None))
                reach = np.array(reach, object)
                length = np.maximum(up(reach * turn + 1, 1 << shift), up(reach * warm + 1, 1 << shift + 11)) + 10
                if reach.max() < 2**40 and length.max() < 2 ** (17 + (key == "q") * draw.integers(-4, 1)) and length.max() * max([1, *lengths]) <= self.limits["score"]:
                    break
                scale //= 2
            lengths = [length.max() * max([1, *lengths])]
            on_heads = (-1, kv) if key == "q" else (kv,)
            self.put(**{key: scale.reshape(*on_heads, 64), key + "_reach": reach.reshape(on_heads), key + "_length": length.reshape(on_heads)})
        cut, keys = layer["o"]["shift"] - layer["v"]["bits"] + 1, self.longest * self.power // 2 + 1
        o = np.clip(self.number(44, H), 18 * self.longest * self.first * ("finer" in self.c), (2**15 - 1 << cut) - keys)
        peak, boost = up(int(o.max()) + keys, 1 << cut), min(self.number(22), self.limits["score"] // lengths[0])
        self.put(cap=cap, often=often, inner_cap=inner_cap, turns=int(bool(on["pos"])), root=turn, o=o.reshape(-1, kv), peak=peak, boost=boost)

        highest, shift = isqrt(2**127 // self.c["rooms"]["width"]), layer["halves"][0]["shift"]
        carried, room = ((before["target"] >> before["shift"] - 1) + 2 * wide) << 24, 2 ** self.limits["inner/length/root"] * 3 // 4
        weight = min(self.number(22), (room - carried) // (wide * 2**9 * H * HEAD * peak), highest // (H * HEAD << 27))
        middle = carried + wide * 2**9 * H * HEAD * weight * peak
        self.matrix("o", 10, width, H * HEAD)
        self.norm("inner", layer["inner"], middle)
        room = 2 ** self.limits["outer/length/root"] // 4
        keep = min(self.number(22), room // middle, highest // 2 // (2**39 + (H * HEAD * weight << 24)) - 1)
        update, reach = 0, self.c["numbers"]["REACH"]
        for name, half, groups, count in (("", layer["halves"][0], dense, 1), ("routed_", layer["halves"][1], self.masks("routed0"), self.sizes["experts"]))[: 1 + bool(on["expert"])]:
            n = int(np.prod(groups))
            [self.coded(name + key, codes[1], count * n * GROUP, inner_cap) for key in ("gate", "up")]
            self.matrix(name + "down", 10, count * width, n * GROUP)
            self.curves(name, half, n)
            h = self.words[self.name + name + "curve"].astype(object) * self.sum + (1 << shift)
            counts = np.minimum(self.number(22, n), (room << shift) // (wide * GROUP * 2**9 * n * h))
            counts = np.minimum(counts, (highest << shift) // (4 * n * (GROUP << 9) * ((reach[0] * reach[1] + reach[2]) * self.sum + (1 << shift))))
            update += int((counts.astype(object) * h).sum())
            self.put(**{name + "counts": counts})
            for key in "silu times gates grain half_silu farthest curve counts".split():
                self.put(**{name + key: (x := self.words[self.name + name + key]).reshape(*groups, *x.shape[1:])})
        if on["expert"]:
            self.matrix("router", 16, self.sizes["experts"], width)
        end = keep * middle + up(wide * GROUP * 2**9 * update, 1 << shift)
        self.put(weight=weight, keep=keep, middle=middle, end=end)
        self.norm("outer", layer["outer"], end)


def given(m, name, data, on=(), fitted=Integer.fitted):
    own = fitted(m, name, data, on)
    if (x := getattr(m.menu, "given", {}).get(f"{m.name}/ints/{name}")) is None:
        return own
    return m.F.public(own.axes, np.reshape(x, [a.size for a in own.axes])) if np.ndim(x) else int(x)


class Opened(drawing.Opened):
    KINDS, REACHING = {"ints": Integer}, {"ints": Reaching}

    def shown(self, name, value, on, limits):
        return self.F.public(on, self.given[name]) if name == "model/ints/warm" else value


def worded(name, a, bufs, config):
    """The calls, with their numbers from the words."""
    if not name.startswith("ints_"):
        return menu_calls.call(name, a, bufs, config)
    words, a, join = config["words"], dict(a), config.get("join", dict(live=0, finer=0))
    word, norm = lambda key: words[f"{a['layer']}/ints/{key}"], "outer" if "gain" in a else "inner"
    a |= {key: word(own) for key, own in dict(eps=norm + "_eps", gain="gain", keep="keep", weight="weight", boost="boost").items() if key in a}
    a |= {key: a[key] | {"scale": word(key).astype(np.int64)} for key in "qk" if key in a}
    a |= {"scale": [int(x) << join["live"] + join["finer"] for x in word("o").ravel()]} if "exp" in a and "scale" in a else {}
    halves = []
    for half, own in zip(a.get("halves", ()), ("", "routed_")):
        forms, times = word(own + "silu"), word(own + "times").ravel()
        groups = [dict(forms=x, gate=96 // (1 + int(n))) for x, n in zip(forms.reshape(-1, *forms.shape[-2:]), times)]
        halves.append(half | dict(groups=groups, counts=word(own + "counts").ravel().astype(np.int64), weight=1, loud=1))
    tables = {f: words["model/ints/" + f].reshape(-1, 64)[: config["positions"]].astype(np.int64) for f in ("cos", "sin")}
    tables |= {"warmth": words["model/ints/warm"]} if "join" in config else {}
    menu_calls.call(name, a | {"halves": halves}, bufs, config | tables)


def in_class(c, member, drawn, opening, filled):
    run = lambda m, name, args, *more, old=Integer.run: old(m, name, args | {"layer": m.name}, *more)
    with patch.object(Integer, "fitted", given), patch.object(Integer, "run", run):
        made = Opened(c, member, drawn.words)
    n, spans, chunks = c["positions"], c["positions"] // 32, c.get("chunks", 1)
    requests = drawing.requests_for(c | dict(positions=n * chunks, slots=c["slots"] // chunks or 1), draw)[: None if chunks == 1 else 2 * c["cards"] // chunks]
    trace, first = Trace(made.F, {}), np.zeros((c["cards"], c["slots"] * spans), int)
    if made.layout:
        first = np.frombuffer(layout_bytes(requests, c["cards"], c["slots"], spans), "<u4").reshape(c["cards"], -1)
        trace.buffer(made.layout.first)[:], trace.buffer(made.layout.depth)[:] = first, np.arange(first.shape[1]) % spans - first
    unused = opening.lines("head/unused", 1, 1024)[0]
    counted = lambda args, logits: (as_logits(args, logits) - (unused << 31), args["unit"] - 10)
    half = lambda m, a, *more, old=calls.Call.half: old(m, a, *more) * np.repeat(a["counts"], GROUP)
    with patch.object(ends_calls, "counted", counted), patch.object(calls, "Steps", drawing.Planes), patch.object(calls.Call, "half", half):
        trace.run(worded, drawn.folder, made.F.program.header["config"] | {"request_lines": requests, "words": drawn.words})
    faults = [x for x in trace.faults() if not x.startswith("the digits of")]
    assert not faults, "\n".join(faults)

    by_row = lambda a, *on: trace.evaluate(a, (*made.T, *on)).reshape(first.size * 32, -1)
    [X], ends = [a for a in made.F.stores if a.name == "head/input"], made.both
    tokens = by_row(ends.deal_out(ends.fed) if chunks > 1 else ends.fed)[:, 0].astype(int)
    taps, capped = [by_row(s.x, *made.D) for s in made.streams], by_row(sum(made.caps))[:, 0] > 0
    logits = by_row(ends.logits(X, ends.head["lines"]) - ends.drop, *ends.V) >> 11
    text, order = np.repeat(np.arange(first.size) // spans * spans + first.ravel(), 32), np.arange(len(tokens))
    if chunks > 1:
        text = order // n // chunks
        order = (text * chunks + np.repeat(chunks_of(c["cards"], chunks), n)) * n + order % n
    for rows in (own[np.argsort(order[own])] for x in np.unique(text) for own in [np.flatnonzero(text == x)]):
        own = passed(filled, tokens[rows])
        for j, (a, b) in enumerate(zip(own.taps, taps, strict=True)):
            assert (a == b[rows]).all(), f"place {j}, rows {np.unique(np.nonzero(a != b[rows])[0])[:9]}"
        assert (own.logits(np.arange(len(rows))) == logits[rows]).all() and (own.capped == capped[rows]).all() and not own.clamped.any()
    print(f"equal on {len(np.unique(text))} texts, {capped.mean():.2f} capped, {len(np.unique(taps[-1]))} values")


def hidden(name, seed, folder):
    member, public = skeleton(c := class_of(name), full := f"{name}-{seed}" == "round-0"), constants(c)
    Mask.made.clear(), Menu(c, member, trial=True, plan=False)
    masks = {name: 1 * (np.arange(x.room) < x.live) for name, x in Mask.made.items() if not x.unit}
    switches = {f"layer{i}/ints/turns": int(x["rotary"]) for i, x in enumerate(member["settings"]["layers"])}
    opening = Opening(folder, masks | switches | {"model/ints/warm": [0, heats := int(draw.integers(2))]})
    drawn = Drawn(public, (sizes := committed(public, opening)) | {"heats": heats, "quiet": full}, folder, lambda x: held.parts(opening, x))
    (folder / "private.json").write_text('{"config": {"padding": {}}}')
    with patch.object(IntegerRanges, "state_digits", lambda *_: None):  # The commit program leaves these out.
        opening = Opening(folder, drawing.committed(c, member, drawn.words | {"folder": folder}))
    print(sizes)
    filled, (a, _) = (own := member_of(small(c), opening)), own["layers"][0]
    for n in c["lengths"]:
        in_class(classes.in_room(c, n), member, drawn, opening, filled)
    each = lambda f, more=0: f"by_layer({[f(x) + more * (not i) for i, x in enumerate(own['layers'])] + [1] * (4 - len(own['layers']))})"
    for text, value in {
        "out_scale = private, norm": lambda k: f"out_scale = {each(lambda x: x[0]['out_scale'], k)}, norm",
        "scale = private, shift = 11, mask": lambda k: f"scale = {own['head']['scale'] ^ k}, shift = 11, mask",
        "private kv_heads <= 32 step 4": lambda k: f"kv_heads = {a['kv_heads'] + 4 * k}",
        "depth <= 4": lambda k: f"depth <= {len(own['layers']) - k}",
        "used_tokens = private": lambda k: "used_tokens = " + ("all" if k else "private"),
    }.items():
        assert member_of(small(c, (text, value(0))), opening) and refused(small(c, (text, value(1))), opening), text


def refused(s, opening):
    try:
        member_of(s, opening)
    except ValueError:
        return True


def turns(*_):
    """A public theta gives the converter's table."""
    own = dict(theta="5e5", scaling="none", amplitude=2048, table="recurrence", period="none")
    assert (plain.rope(own, 1024) == np.reshape(angles.of_base(dict(theta=500000, amplitude=2048), 1024)["table"], (2, -1, 64))).all()
    assert plain.log_position(dict(scale="1e-1", floor=1, offset=0), 32).tolist() == classes.WARMTH


def main(case):
    global draw
    plain.workers().submit(int)  # while this process is small
    draw = np.random.default_rng([*case.encode()])
    name, _, kind = case.partition("-")
    (folder := ROOT / "out/reference_transformer" / case).mkdir(parents=True, exist_ok=True)
    (hidden if name in CLASSES else turns if name == "turns" else public)(name, kind, folder)


if __name__ == "__main__":
    every = [f"{x}{y}" for x in ("coarse", "cells", "fine", "lean", "long", "longer") for y in ("", "-random", "-extreme")]
    every += ["turns"] + [f"{x}-{i}" for x in CLASSES for i in range(3)]
    if len(sys.argv) == 2:
        sys.exit(main(sys.argv[1]))
    run = lambda case: subprocess.run([sys.executable, __file__, case], capture_output=True, text=True)
    with ThreadPoolExecutor(len(os.sched_getaffinity(0)) // 3) as pool:
        done = dict(zip(cases := sys.argv[1:] or every, pool.map(run, cases)))
    for case, x in done.items():
        print(case, x.stdout.strip().replace("\n", " | "), x.stderr[-1500:] * bool(x.returncode))
    sys.exit(any(x.returncode for x in done.values()))
