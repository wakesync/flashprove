# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What planner, cards and Lean's programs take of public numbers in integers (spec/TAKEN.md, range_check = keygen)."""

import json
import re
from itertools import product
from math import gcd, prod
from pathlib import Path
from traceback import extract_tb
from types import SimpleNamespace

import numpy as np

from functions.ints.cells import exp_cells, wider
from functions.ints.rules import Llama
from functions.ints.settings import BY_STEP, GATE_SCALES, GROUP, HEAD, Steps, holds, inner_code, logit_bits, stream_code, weight_bits, weight_digits, weight_shapes
from plan.extra import extra
from statement.limits import keys, offered

CHUNK, BLOCKS, CARDS, DEEPEST = 8192, (1024, 2048), 8, 96
# A card's bytes for a token's neuron, channel, entry of q and score, and for all of a batch, by loads without cards (run/long/fit.py)
NEURON, CHANNEL, ENTRY, SCORE, SHORT, LONG = 20, 60, 47, 7.6, 62e9, (29e9, 36.3e9)
STAGES = {2**16: 185, 2**17: 210, 2**18: 460}  # by length, for bits and bytes
PAIR, STAGE = 865 * 10**8, 62 * 10**6  # bytes of weights in a tree, and places of tables in a stage
RANGES = {  # least and most
    "RMSNorm.eps": (1, 2**90 - 1),
    "RMSNorm.target_norm": (1, 2**31 - 1),
    "RMSNorm.shift": (1, 41),
    "RMSNorm.residual_gain": (1, 2**62),
    "CodedLinear.max_sum": (1, holds(3)),
    "RoPE.theta": (2, 2**46),
    "RoPE.amplitude": (512, 2**13),
    "Attention.q_scale": (0, 2**16 - 1),
    "Attention.k_scale": (0, 2**16 - 1),
    "Attention.q_shift": (8, 31),
    "Attention.k_shift": (8, 31),
    "Attention.v_shift": (1, 20),
    "Attention.v.bits": (3, 15),
    "Attention.q_spectral_bound": (2**12, 2**40 - 1),
    "Attention.k_spectral_bound": (2**12, 2**40 - 1),
    "Attention.score_scale": (1, 1),
    "Attention.softmax.shift": (6, 25),
    "Attention.pv_scale": (1, 2**60),
    "Attention.pv_shift": (1, 48),
    "Attention.out_scale": (1, 2**24),
    "blockwise.rescale_bits": (0, 22),
    "blockwise.guard_bits": (0, 8),
    "blockwise.rescale_factors": (1, 2**22),
    "MLP.shift": (1, 31),
    "MLP.down_scale": (1, 2**24),
    "MLP.residual_scale": (1, 2**24),
    "piecewise.cut": (1, 24),
    "piecewise.steps": (1, 24),
    "piecewise.line": (-(2**15), 2**15),
    "piecewise.lag": (-(2**15), 2**15),
    "piecewise.slope": (-127, 127),
    "piecewise.lift": (-(2**14), 2**14),
    "MoE.gate.shift": (12, 48),
    "Head.proj.max_sum": (2**15, 2**31),
    "Head.shift": (0, 16),
}
WIDTHS = {  # by table and field: the most planes, and what lowers them
    ("length", "root"): (55, "the longest input of RMSNorm; lower out_scale, down_scale or residual_scale"),
    ("scale", "m"): (40, "RMSNorm.target_norm x 2^shift over the root of eps; lower shift, or raise eps"),
    ("scale", "over"): (50, "RMSNorm.residual_gain x the longest input"),
    ("rest", "excess"): (19, "RMSNorm.target_norm past out's bits"),
    ("inner", "excess"): (18, "RMSNorm.target_norm past out's bits"),
    ("heads", "m"): (30, "Attention.pv_scale over the softmax's first entry"),
    ("scores", "gap"): (41, "Attention.q_spectral_bound x k_spectral_bound"),
    ("neurons", "left"): (31, "MLP.gate_scale x max_sum"),
    ("share", "over"): (20, "the largest logit of MoE.router over 2^shift of gate; raise that shift"),
    ("choice", "gap"): (63, "the largest logit of MoE.router x experts"),
}
STOPS = {  # the planner's words, and those of the texts
    r"/(outer|inner): m could be 0": "RMSNorm.target_norm x 2^shift is under the longest input, or over 2^60",
    r": m could be 0": "Attention.pv_scale is under the largest sum of the softmax",
    r"o is too coarse|m is too coarse": f"Attention.pv_scale is under 18 x {CHUNK} x the softmax's first entry, or in a causal layer of a longer key pv_scale x 2^guard_bits under 18 x its length x that entry",
    r"(q|k) could leave": "Attention.q_scale or k_scale x amplitude x max_sum (at least 2^22) over 2^shift can pass two bytes",
    r"o could leave": "Attention.pv_scale x 2^(v's bits - 1) over 2^pv_shift can pass 15 bits",
    r"score could pass": "Attention.q_spectral_bound x k_spectral_bound can give a score past 2^39",
    r"a reach is out": "Attention.q_spectral_bound and k_spectral_bound: the least squared must pass 2^11 x the power of two over the largest",
    r"neuron could leave": "MLP.act can leave its bytes: a - lag two, slope one, the curve and the neuron three; raise cut or shift",
    r"too many steps": "piecewise.steps: a stage has at most 8 bits",
    r"line\[2\]": "piecewise.line: odd and the last four entries lie within 127, and all from odd on want cut from 5",
    r"first segment": "blockwise.rescale_factors begins with its largest, 2^rescale_bits",
    r"curve|gate's form": "MoE.gate: this curve isn't offered at the router's largest logit",
}


def settings_of(model):
    if type(own := model.get("settings")) is dict:
        return own
    if own:
        return json.loads(Path(own, "settings.json").read_text())
    return next(json.loads(x.partition(b"\n")[0]) for x in model["files"].values() if x.startswith(b'{"shape"'))


def norms(s):
    yield -1, s["start"], stream_code(s)
    for i, x in enumerate(s["layers"]):
        yield from ((i, x["inner"], inner_code(x)), (i, x["outer"], stream_code(s)))


def numbers(s):
    """Field, layer and values."""
    yield from (("CodedLinear.max_sum", -1, [s["sum"]]), ("Head.proj.max_sum", -1, [s["logit"]]), ("Head.shift", -1, [s["unit"] - 10]))
    yield from ((f"RoPE.{key}", -1, [x]) for key, x in s["rotary"].items())
    for i, x, _ in norms(s):
        own = dict(eps=x["eps"], target_norm=x["target"] >> x["shift"], shift=x["shift"], residual_gain=x.get("gain", 1))
        yield from ((f"RMSNorm.{key}", i, [y]) for key, y in own.items())
    for i, x in enumerate(s["layers"]):
        own = {f"{a}_{b}": x[a].get(key, ()) for a in "qk" for b, key in dict(scale="scale", shift="shift", spectral_bound="reach").items()}
        own |= {"v_shift": x["v"]["shift"], "v.bits": x["v"]["bits"], "score_scale": x["q"].get("boost", 1), "softmax.shift": x["exp"].get("cell", ())}
        own |= dict(pv_scale=x["o"]["scale"], pv_shift=x["o"]["shift"], out_scale=x["o"]["weight"])
        own = {f"Attention.{key}": y for key, y in own.items()} | {"MLP.residual_scale": x["keep"]}
        own |= {f"blockwise.{name}_bits": x["join"][key] for name, key in (("rescale", "live"), ("guard", "finer")) if "join" in x}
        own["blockwise.rescale_factors"] = x.get("join", {}).get("weights", ())
        own |= {"MoE.gate.shift": x["router"]["sigmoid"]["low"]} if x["router"] else {}
        yield from ((key, i, np.ravel(np.array(y, object))) for key, y in own.items())
        for half in x["halves"]:
            yield from (("MLP.shift", i, [half["shift"]]), ("MLP.down_scale", i, [half["weight"], half["weight"] * half.get("loud", 1)]))
            yield "piecewise.steps", i, np.ravel(half["stages"])
            yield from ((f"piecewise.{key}", i, np.hstack([group[key] for group in half["groups"]])) for key in ("cut", "line", *BY_STEP))


def where(i):
    return f"in layer {i}" if i >= 0 else ""


def ranged(s):
    for field, i, values in numbers(s):
        least, most = RANGES[field]
        for x in (min(values), max(values)) if len(values) else ():
            yield least <= x <= most, offered(field, int(x), f"{least} to {most}", where(i))


def tied(s, turns):
    """Sizes and numbers against each other."""
    d = s["shape"]["width"]
    yield s["rotary"]["theta"] % 1 == 0, offered("RoPE.theta", str(s["rotary"]["theta"]), "whole numbers")
    yield weight_bits("head", s, {}) == 8, "Head.proj = Linear isn't offered beside range_check = keygen; offered: CodedLinear"
    yield s["logit"] >> s["unit"] >= 32, offered("Head.proj.max_sum", s["logit"], f"from 32 x 2^(10 + shift) = {32 << s['unit']}")
    yield (n := logit_bits(s)) <= min(32, s["unit"] + 20), f"Head.mask_bits = {n - 1} isn't offered; offered: up to 31 and shift + 29"
    yield "used" not in s.get("words", {}) or s["logit"] + (32 << s["unit"]) <= 1 << n - 1, (
        f"Head.proj.max_sum = {s['logit']} isn't offered beside used_tokens; offered: up to 2^mask_bits less 32 x 2^(10 + shift)"
    )
    yield 1024 <= turns <= CHUNK, offered("context", turns, f"1024 to {CHUNK}, and more beside blockwise")
    for i, x, code in norms(s):
        yield 3 - x.get("unsigned", 0) <= x["top"] <= (n := code.bits + 3 - ("gain" in x)), offered("clamped.saturating_bits", x["top"], f"2 (signed: 3) to {n}", where(i))
        yield (n := x["target"] >> x["shift"]) ** 2 <= d << 2 * code.bits + 4, offered("RMSNorm.target_norm", n, "up to the root of d_model x 2^(bits - 1), or all rows clamp", where(i))
        for most in [s["sum"]] + [s["logit"]] * (x is s["layers"][-1]["outer"]):
            yield 0 < code.cap(x, d, most) < 128**6, f"max_sum = {most} over RMSNorm.target_norm leaves rows no room, or more than 2^42 in squares, {where(i)}"
    for i, x in enumerate(s["layers"]):
        listed = "cells" in x["exp"] and x["exp"] in [exp_cells(x["exp"]["cell"] + 1, *own) for own in ((True,), (False, wider))]
        yield listed, f"Attention.softmax: bit_curve isn't offered, {where(i)}; offered: exp16, exp18"
        yield "reach" in x["q"] and "reach" in x["k"], f"Attention.q_spectral_bound or k_spectral_bound = none isn't offered, {where(i)}; offered: a number for each head"
        yield 3 <= x["v"]["top"] <= x["v"]["bits"], offered("Attention.v.saturating_bits", x["v"]["top"], "3 to its bits", where(i))
        for key in "qk":
            yield 3 * d <= 64 << x[key]["shift"], offered(f"Attention.{key}_shift", x[key]["shift"], "2^(6 + shift) from 3 x d_model on", where(i))
        if x["router"]:
            yield x["router"]["bits"] + inner_code(x).bits + 3 < 30, f"MoE.gate: out_bits and the norm's bits add up to at most 29, {where(i)}"
        for half in x["halves"]:
            steps = half["stages"]
            cells, planes = 1 + sum((1 << step - steps[0][1]) * (2**bits - 1) for bits, step in steps if step >= steps[0][1]), sum(bits for bits, _ in steps)
            rising = [step for _, step in steps] == sorted(step for _, step in steps) and all(bits + step <= 30 for bits, step in steps)
            yield rising and cells <= 256 and planes <= 16, (
                f"piecewise.steps isn't offered {where(i)}; offered: rising steps, 16 bits in all, that span under 256 of the first, and bits + step up to 30"
            )
            for group in half["groups"]:
                yield GATE_SCALES % group["gate"] == 0, offered("MLP.gate_scale", group["gate"], f"divisors of {GATE_SCALES}", where(i))
                yield group["cut"] <= steps[0][1], offered("piecewise.cut", group["cut"], "up to the first step", where(i))
            sums = np.array([group[key] for group in half["groups"] for key in ("lag", "lift")]) @ Steps(steps).planes.T
            yield abs(sums).max() < 2**15, f"piecewise.curves: lag or lift adds up to more than 15 bits in a cell, {where(i)}"
    if "chunk" in s:
        yield len({*s["warmth"]}) > 1 or all(x["rotary"] for x in s["layers"]), "Attention.temperature = none isn't offered beside blockwise and mask = causal"
        yield s["chunk"] == CHUNK, offered("blockwise.chunk", s["chunk"], CHUNK)
        for i, x in enumerate(s["layers"]):
            join = dict(live=0, finer=0, keys=CHUNK) | x.get("join", {})
            yield join["keys"] in BLOCKS, offered("blockwise.block", join["keys"], BLOCKS)
            yield len(join.get("weights", ())) < 32, f"blockwise.rescale_factors has at most 31 entries, {where(i)}"
            yield x["rotary"] or x["q"]["shift"] <= 20, offered("Attention.q_shift", x["q"]["shift"], "up to 20", "beside log_position")
            yield x["o"]["shift"] + join["live"] + join["finer"] <= 80, f"pv_shift + rescale_bits + guard_bits is at most 80, {where(i)}"


def widths(s, model, long=False):
    """What the rules derive from the numbers."""
    tables = {t.name: {key: len(x) for key, x in t.fields.items()} for t in model.F.tables}
    for (name, fields), ((table, key), (most, why)) in product(tables.items(), WIDTHS.items()):
        if re.search(f"[/_]{table}$", name) and key in fields:
            yield fields[key] <= most + 10 * (long and table == "heads"), f"{why}: {fields[key]} bits in {name}, and {most} are offered"
    for name, fields in tables.items():
        if re.search("/(stream/rest|inner)$", name):
            yield fields["low"] + fields.get("code", 14) + fields["excess"] <= 64, f"RMSNorm.shift and target_norm take more than 64 bits in {name}"
        yield not name.endswith("/keys") or sum(fields.values()) <= fields["rest"] + 32, (
            f"Attention.v_shift, v's bits and what max_sum (at least 2^22) has past them take more than 32 bits in {name}"
        )
        yield not re.search("scores$|neurons$", name) or sum(fields.values()) <= 64, f"an entry of {name} takes more than 64 bits"
        yield not name.endswith("/share") or sum(fields.values()) - fields["gates"] <= 64, f"MoE.gate takes more than 64 bits in {name}"
    for name, seen in model.seen.items() if long else ():
        yield seen.bound < 2**31, f"Attention.q_spectral_bound x k_spectral_bound can give a score past 2^31 in {name}, which isn't offered past {CHUNK} tokens"
    heads = s["shape"]["queries"] * s["shape"]["key_heads"]
    for i, x in enumerate(s["layers"]):
        n = long and x["exp"]["cell"] + x["exp"]["pins"] - 1
        yield not long or model.seen[f"layer{i}"].bound >> n, (
            f"Attention.q_spectral_bound x k_spectral_bound bound a score by less than 2^{n} {where(i)}, which isn't offered past {CHUNK} tokens"
        )
        total = x["keep"] * (middle := 2**39 + (x["o"]["weight"] * HEAD * heads << 14 + weight_bits("o", s, x)))
        for name, half in zip(("", "routed_"), x["halves"]):
            left, steps = tables[f"layer{i}/{name}neurons"]["left"], Steps(half["stages"])
            spans = [abs(steps.coefs(group, s["sum"] * group["gate"], left)).sum(1).tolist() for group in half["groups"]]
            peaks = [((a * b + v) * s["sum"] >> half["shift"]) + 2 for a, b, v in spans]
            total += half["weight"] * (sum(peaks) + (half.get("loud", 1) - 1) * peaks[-1]) * GROUP << weight_bits("down", s, x) - 1
        yield max(middle, total) < holds(7), f"out_scale, down_scale and residual_scale can take the stream past seven bytes, {where(i)}"


def worded(why):
    at = re.match(r"(layer\d+|start)", why := str(why) or extract_tb(why.__traceback__)[-1].line)
    return next((y for x, y in STOPS.items() if re.search(x, why)), why) + (f" ({at[1]})" if at else "")


def spread(s, own):
    long, still = extra("functions.planes.small"), sum(not x["rotary"] for x in s["layers"])
    yield from widths(s, long.SmallWhole(s, CARDS, 1, max(n for _, n, _ in own), plan=False, rooms=[2**99] * 4, places=2**99), True)
    for slots, n, _ in own:
        yield CARDS * n <= 128 * (block := s["layers"][0]["join"]["keys"]), offered("Key.length", CARDS * n, f"up to {128 * block}", f"beside block = {block}")
        usual = long.chosen(SimpleNamespace(cards=CARDS, slots=slots, positions=n, toy=False))
        one = long.SmallWhole(s | {"layers": s["layers"][:1]}, CARDS, slots, n, plan=False, **usual)
        stages = 2 + len(s["layers"]) * len(one.own_ends(one.planes)) + still * one.earlier_plan(one.planes).ahead
        most = next(x for length, x in STAGES.items() if CARDS * n <= length)
        yield stages <= most, f"layers, heads and Key.slots: length {CARDS * n} takes {stages} stages of the proof, and {most} are offered"


def derived(s, turns, own, long):
    try:
        found = [*widths(s, Llama(s, CARDS, CARDS, 32, turns=turns, plan=False)), *seated(s, own, long)]
        if long and all(holds for holds, _ in found):
            found += spread(s, own)
    except (AssertionError, ValueError) as why:
        found = [(False, worded(why))]
    return found


def refusals(model):
    s, long = settings_of(model), model.get("spread")
    turns, own = model.get("turns") or s.get("chunk", CHUNK), [x for x in keys(model) if x[0]]
    yield from ranged(s)
    yield 2 <= len(s["layers"]) <= DEEPEST, offered("layers", f"{len(s['layers'])} of them", f"2 to {DEEPEST}")
    yield from tied(s, turns)
    yield not long or s["shape"]["key_heads"] in (8, 16, 32), offered("Attention.kv_heads", s["shape"]["key_heads"], "8, 16, 32", f"past {CHUNK} tokens")
    yield not long or "rooms" in model, f"Key.name is due past {CHUNK} tokens"
    yield not long or s["shape"]["queries"] <= 6, f"Attention.heads over kv_heads is at most 6 past {CHUNK} tokens"
    for _, n, _ in own if long else ():
        yield n.bit_count() == 1, offered("Key.length", CARDS * n, "powers of two", f"past {CHUNK} tokens")
    yield from derived(s, turns, own, long)


def seated(s, own, long):
    """Keys against the cards' memory and the largest matrix."""
    shape, layers = s["shape"], s["layers"]
    files = [weight_shapes(shape, x, stream_code(s)) for x in layers]
    held = [sum(prod(n) * weight_digits(key, s, x) / CARDS ** key.startswith("routed") for key, n in own.items()) for x, own in zip(layers, files)]
    pairs = [sum(prod(n) for own in files[i : i + 2] for key, n in own.items() if key.endswith(("gate", "up"))) for i in range(0, len(files), 2)]
    yield max(pairs) <= PAIR, f"MoE.experts x hidden x d_model: gate and up of two layers have {max(pairs):,} bytes, and the commitment takes {PAIR:,}"
    neurons, heads = max(GROUP * sum(len(half["groups"]) for half in x["halves"]) for x in layers), shape["queries"] * shape["key_heads"]
    row = NEURON * neurons + CHANNEL * shape["width"] + ENTRY * HEAD * heads
    places = neurons / 96 + (shape["width"] + HEAD * heads) / 24
    for slots, n, _ in own:
        yield n % 256 == 0, offered("Key.length", n, "multiples of 256")
        ahead = 2 + (n <= 2048 and not long)
        left = -1.3 * max(sum(held[i : i + ahead]) for i in range(len(held)))
        if long:
            most = min((left + LONG[CARDS * n > 2**17]) // (n * row), 24_576 // n if CARDS * n < 2**17 else 1, 2**18 // (n * shape["key_heads"]))
        else:
            most = (left + SHORT) // (n * (row + SCORE * heads * (n + 32) / 2))
            most = min(most, STAGE // (n * (places + heads * (n + 32) / 64 / gcd(shape["key_heads"], 4))))
        times = 1 if long else CARDS
        yield slots <= most, offered("Key.slots", times * slots, f"up to {times * max(int(most), 0)}", f"at length {n * CARDS // times} with these sizes")
