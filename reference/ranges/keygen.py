# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The ranges of weights under range_check = keygen (spec/semantics/int_transformer.md)."""

from math import isqrt

import numpy as np

from reference.int_transformer import C, HEAD

LINES = 2**11


def blocks(W, step=LINES):
    """All lines of the file, also those behind the vocabulary."""
    count = W.opening.digits(W.name, W.digits * W.shape[-1])
    return (W.rows(range(i, min(i + step, count))) for i in range(0, count, step))


def fits(x, bits):
    return -(2 ** (bits - 1)) <= x.min() and x.max() < 2 ** (bits - 1)


def longest(x):
    """The most of a line's squares."""
    return int((x.astype(float) ** 2).sum(-1).max())


class Coded:
    """CodedLinear behind a norm."""

    def __init__(self, p, norm, D):
        code = C["codes"][norm["code"]]
        r, self.f, b = (coefs := np.array(code["coefs"])).shape
        self.places, self.gauge = D // r, np.vstack([coefs[:, :, -1], 64 * np.array(code["across"])])
        self.cap = (p["max_sum"] * 2 ** (b - 1)) ** 2 // (((norm["target_norm"] >> 3) + isqrt(D) // 2 + 2) ** 2 + self.places * code["strays"])
        self.often, self.bars = -(-p["max_sum"] ** 2 // self.cap), code["bars"] * (p["nonlinearity_bound"] != "none")

    def y(self, x):
        return (self.gauge @ x.reshape(len(x), self.f, -1)).reshape(len(x), -1).astype(float)

    def facts(self, x, looser=1):
        yield "short", longest(self.y(x)) <= self.cap
        yield "straight", all(longest(np.array(a) @ x.reshape(len(x), self.f, -1)) <= self.places * bar * looser for a, bar in self.bars)

    def gram(self, x):
        return ((y := self.y(x)) @ y.T).astype(np.int64).astype(object)


def reached(gram, often, first, scale, reach, d):
    """With the root that a prover would take."""
    scale = np.tile(np.array(scale, object), 2)
    left = (reach**2 - 2 ** (d + 11)) * np.eye(HEAD, dtype=int).astype(object) - np.outer(scale, scale) * (often * gram + np.outer(first, first))
    try:
        T = np.rint(np.linalg.cholesky(left.astype(float) + 2.0**d * np.eye(HEAD))).astype(np.int64).astype(object)
    except np.linalg.LinAlgError:
        return False
    return fits(left - T @ T.T, d + 5)


def heads(p, key, code):
    first, reach = p["W"]["first_k"].whole().reshape(-1, HEAD).astype(object), p.get(key + "_spectral_bound", "none")
    for h, x in enumerate(blocks(p["W"][key], HEAD)):
        yield from code.facts(x)
        if reach != "none":
            yield "reach", reached(code.gram(x), code.often, first[h] if key == "k" else 0 * first[0], p[key + "_scale"][h], reach[h], max(reach).bit_length())


def typed(W, form):
    within = lambda x: form["low"] <= x.min() and x.max() <= form["high"] if form["is"] == "range" else fits(x, form["width"])
    return W.name, (("bits", within(x)) for x in blocks(W))


def files(m):
    """Each with its facts."""
    D, norm, head = m["d_model"], m["embedding"]["norm"], m["head"]
    for a, b in m["layers"]:
        yield from (typed(a["W"][key], form) for key, form in dict(first_k=a["first_kv"], first_v=a["first_kv"], o=a["out"]["weights"]).items())
        yield from ((a["W"][key].name, heads(a, key, Coded(a["qkv"], norm, D))) for key in "qkv")
        for p in [b] if b["is"] == "MLP" else [b["shared"], b["expert"]]:
            code = Coded(p["gate_up"], a["norm"], D)
            yield from ((p["W"][key].name, (y for x in blocks(p["W"][key]) for y in code.facts(x))) for key in ("gate", "up"))
            yield typed(p["W"]["down"], p["down"]["weights"])
        if b["is"] == "MoE":
            yield typed(b["W"]["router"], b["router"]["weights"])
        norm = b["norm"]
    yield from (typed(m["embedding"]["W"]["lines"], m["embedding"]["weights"]), typed(head["W"]["lines"], head["proj"]["weights"]))
    if head["proj"]["is"] == "Linear":
        facts = lambda x, _: [("short", longest(x) <= head["max_logit"] ** 2 // ((norm["target_norm"] >> 2) + isqrt(D) + 2) ** 2)]
    else:
        facts = Coded(head["proj"], norm, D).facts
    for i, x in enumerate(blocks(head["W"]["lines"])):
        yield "head/lines", [("unused", not x[max(m["vocab"] - m["unused"].sum() - i * LINES, 0) :].any()), *facts(x, 4)]


def faults(m, opening=None):
    return [*dict.fromkeys(f"{name}: {fact}" for name, facts in files(m) for fact, holds in facts if not holds)]
