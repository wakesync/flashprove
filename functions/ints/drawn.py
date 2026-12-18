# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up weights that keep a spec's public numbers (run/drawn.py). Blocks add little to the stream, so the chat form's last token picks the answer."""

import json
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import inf, isqrt

import numpy as np

from functions.ends.rules import LINES, START, VOCABULARY
from functions.ints.ranges import LOOSER, STRAIGHT
from functions.ints.settings import CARRY_BITS, CARRY_SHIFT, CODES, GROUP, HEAD, Steps, inner_code, save, stream_code, weight_bits, weight_digits, weight_shapes
from functions.ints.takes import settings_of
from plan.common import cores
from run.made_up import CONTROLS, MUTE, worded

SOME, FILL, BYTE = 4093, 0.5, 35  # FILL is the longest line, as a share of its cap, and BYTE the largest rms of weights


def passes(norm, length):
    """The length of x, for a row of this length, and the carry."""
    root = (length**2 + norm["eps"]) ** 0.5 + 1
    return 2 * norm["target"] / 2 ** norm["shift"] * length / root, norm.get("gain", 0) * root / 2**CARRY_SHIFT


def lengths(s, first, most=2 ** (CARRY_BITS - 2)):
    """By layer those of x and of V1, from that of an embedding's line. Nothing if a carry could meet its cap."""
    found, (x, carry) = [], passes(s["start"], first)
    for layer in s["layers"]:
        if carry > most:
            return None
        found.append((x, middle := x * round(min(carry, 2**CARRY_BITS))))
        x, carry = passes(layer["outer"], layer["keep"] * middle)
    return found + [(x, 0)]


def coded(draw, code, y, cap, looser=1):
    """Bytes on which the code's inputs count y."""
    straight = np.linalg.svd(code.across.astype(float))[2][len(code.across) :].T
    y = y.reshape(len(y), code.inputs, -1)
    w = np.rint(straight @ np.linalg.inv(code.along @ straight) @ y).clip(-128, 127).astype(int)
    for times, most in STRAIGHT[code].items():
        while (off := ((np.array(times) @ code.across @ w) ** 2).sum(1) > looser * most * w.shape[-1]).any():
            w[off] = np.trunc(w[off] * 0.9)
    return code.shorten(w.reshape(len(y), -1), cap).reshape(len(y), -1)


def entry(code, x, cap, width, wanted):
    """The rms of y that gives sums of this rms on an x of this length, if lines may be so long, and that of the sums."""
    each = min(wanted * 16 * code.half / max(x, 1), FILL * (cap / width) ** 0.5, BYTE * np.linalg.norm(code.along) / code.inputs)
    return each, each * x / 16 / code.half


def layer_files(s, folder, seed, sizes, i):
    draw, layer, width, code = np.random.default_rng([seed, i]), s["layers"][i], s["shape"]["width"], stream_code(s)
    (x, middle), part, shapes = sizes[i], 0.4 / (len(s["layers"]) * width) ** 0.5, weight_shapes(s["shape"], layer, code)
    cap = code.cap(s["layers"][i - 1]["outer"] if i else s["start"], width, s["sum"])

    def plain(key, rms):
        most = 2 ** (weight_bits(key, s, layer) - 1)
        return draw.normal(0, min(rms, most / 4), shapes[key][-2:]).round().clip(-most, most - 1).astype(int)

    def put(key, one):
        if not (many := shapes[key][:-2]):
            return save(folder / f"layer{i}/{key}", one, weight_digits(key, s, layer))
        with open(folder / f"layer{i}/{key}", "wb") as file:
            for d in range(weight_digits(key, s, layer)):
                one = one + 128 >> 8 if d else one
                [np.roll(one, e, 0).astype(np.int8).tofile(file) for e in range(*many)]

    turn, score = s["rotary"]["amplitude"] if layer["rotary"] else 1, 2 ** layer["exp"].get("cell", layer["exp"].get("low", 5) - 5)
    size = (2 * score / HEAD**0.5 / layer["q"].get("boost", 1)) ** 0.5  # of an entry of q or k
    wanted = {key: size * 2 ** layer[key]["shift"] / turn / max(np.mean(layer[key]["scale"]), 1) for key in "qk"}
    wanted["v"] = 2 ** (layer["v"]["shift"] + layer["v"]["bits"] - 5)
    w, rms = {}, {}
    for key in "qkv":
        each, rms[key] = entry(code, x, cap, width, wanted[key])
        w[key] = coded(draw, code, draw.normal(0, each, (shapes[key][0], width)), cap)
    w |= {f"first_{key}": plain(f"first_{key}", rms[key]) for key in "kv"}
    if "reach" in layer["q"]:
        w["q"], _ = code.shorten_heads(w["q"], 0, layer["q"], cap, s["sum"])
        w["k"], w["first_k"] = code.shorten_heads(w["k"], w["first_k"], layer["k"], cap, s["sum"])
    o = max(layer["o"]["scale"]) * rms["v"] / 2 ** (layer["v"]["shift"] + layer["o"]["shift"]) * layer["o"]["weight"]
    w["o"] = plain("o", part * middle / max(o, 1) / shapes["o"][1] ** 0.5)
    [put(*item) for item in w.items()]

    code, (x, _) = inner_code(layer), passes(layer["inner"], middle)
    cap = code.cap(layer["inner"], width, s["sum"])
    if layer["router"]:
        put("router", plain("router", 2 ** (layer["router"]["sigmoid"]["low"] - 4) / max(x, 1)))
    for name, half in zip(("", "routed_"), layer["halves"]):
        steps, groups = Steps(half["stages"]), half["groups"]
        each, sums = entry(code, x, cap, width, steps.starts[len(steps.starts) // 2] / max(group["gate"] for group in groups))
        curves = (steps.forms(group, np.array([-1, 1]) * round(sums * group["gate"])) for group in groups)
        h = np.array([abs(a * b + v).max() * sums / 2 ** half["shift"] * half["weight"] for a, b, v in curves])
        h[-1] *= half.get("loud", 1)
        for key in "gate", "up":
            put(name + key, coded(draw, code, draw.normal(0, each, (GROUP * len(groups), width)), cap))
        put(name + "down", plain(name + "down", part * layer["keep"] * middle / max((GROUP * h @ h) ** 0.5, 1)))


def weights(s, folder, seed, answer):
    words, width, code = {"vocabulary": VOCABULARY, "lines": LINES} | s.get("words", {}), s["shape"]["width"], stream_code(s)
    most = 2 ** (weight_bits("embedding", s, {}) - 1)
    rms, sizes = next(((x, y) for x in (most / 2**k for k in range(1, 64)) if (y := lengths(s, x * width**0.5))), (most / 4, lengths(s, most / 4 * width**0.5, inf)))
    with ProcessPoolExecutor(min(cores(), 8)) as pool:
        [*pool.map(partial(layer_files, s, folder, seed, sizes), range(len(s["layers"])))]
    draw, on = np.random.default_rng(seed), (words["lines"], width)
    asked = draw.choice([-1, 1], width)
    lines = np.resize((rms * draw.choice([-1, 1], (SOME, width))).astype(np.int32), on)  # Clamps act last on these.
    lines[CONTROLS["<|assistant|>"]] = rms * asked
    save(folder / "embedding/lines", lines, weight_digits("embedding", s))
    cap = code.cap(s["layers"][-1]["outer"], width, s["logit"])
    each, _ = entry(code, sizes[-1][0], cap, width, 2 << s["unit"])
    lines = np.resize(coded(draw, code, draw.normal(0, each, (SOME, width)), cap, LOOSER).astype(np.int8), (on[0], width * code.features // code.inputs))
    lines[answer] = coded(draw, code, max(each * min(14 / isqrt(width), 1), np.linalg.norm(code.along)) * asked[None], cap, LOOSER)
    lines[words.get("used", words["vocabulary"]) :] = lines[MUTE] = 0
    save(folder / "head/lines", lines, 1)


def draw(model, s, out, seed):
    from run.text import CLEAR

    settings = settings_of(model)
    words, answer = {"vocabulary": VOCABULARY, "start": START} | settings.get("words", {}), (model.get("safeguard") or {}).get("clear", CLEAR)
    size, start = words.get("used", words["vocabulary"]), CONTROLS["<|begin|>"] if words["start"] is None else words["start"]
    (out / "converted").mkdir(parents=True)
    weights(settings, out / "converted", seed, answer)
    (out / "converted/settings.json").write_text(json.dumps(settings))
    worded(out, size, start, answer)
    c = dict(hidden_size=settings["shape"]["width"], num_hidden_layers=len(settings["layers"]), vocab_size=size, bos_token_id=start, eos_token_id=CONTROLS["<|end|>"])
    (out / "config.json").write_text(json.dumps({"drawn": True, "model_type": "llama4"} | c))
