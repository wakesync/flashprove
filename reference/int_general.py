# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""numerics = int_general (spec/semantics/int_general.md). Each construct is a dict of its fields (member.py)."""

from functools import partial
from math import isqrt

import numpy as np

from reference.int_transformer import by_group, by_rows, clamped, coded, gate, linear, piecewise_bits, recurrence, rnd, squares, windowed
from reference.run import Run, constants

C, ROWS = constants("int_general"), 128
SHIFT = C["shifts"]
roots = np.frompyfunc(isqrt, 1, 1)


def exp(y):
    return windowed(C["exp"], C["exp"]["shift"], y)


def sigmoid(x):
    return gate({"is": "sigmoid11", "shift": SHIFT["sigmoid"]}, x)[0]


def clamp(y, bits, top):
    return clamped(y, dict(bits=bits, saturating_bits=top, flag="none"))[0]


def dot(a, b):
    """Under the ranges, doubles are exact."""
    return (a.astype(float) @ b.astype(float)).astype(np.int64)


def biased(n, m, one=C["ONES"]):
    """With the constant in the last 32 channels of a block."""
    n, end = n.copy(), (m["bias_block"] + 1) * m["block"]
    n[:, end - 32 : end] = one
    return n


def features(n, m, p):
    return by_rows(coded, biased(n, m), f"code11x{p['bytes']}")


def rms_norm(V, p, place):
    """n, x, carry, and where that met its cap."""
    own, L = C["norms"][place], np.maximum(roots(squares(V) + p["eps"]) + 1, p["min_rms"])
    y = clamp(((own["target"] // L).astype(np.int64)[:, None] * V >> own["shift"]) + 2**13 + 4, 14, own["top"])
    carry = rnd((0 if p["residual_gain"] == "none" else p["residual_gain"]) * L, 32)
    return (y >> 3) - 2**10, 2 * y - 2**14 - 7, np.minimum(carry, 2**24 - 1).astype(np.int64)[:, None], (carry >> 24 > 0).astype(bool)


def factor(p, total):
    """Of Scale, HeadNorm or OutNorm. total() gives the squares."""
    return p["by"] if p["is"] == "Scale" else (p["target"] // (roots(total() + p["eps"]) + 1)).astype(np.int64)[..., None]


def head_squares(p, y):
    high, low = (((x * p["weight"]).sum(-1) @ p["norm_groups"].T).astype(object) for x in divmod(y * y, 2**24))
    return (high << 24) + low


def turned(y, norm, scale, cos, sin):
    """Entries i and i + 64 of a head are a pair."""
    a, b = np.split(factor(norm, partial(head_squares, norm, y)) * y, 2, -1)
    return rnd(np.concatenate([scale * (cos * a - sin * b), scale * (cos * b + sin * a)], -1), SHIFT["qk"])


def attention(p, f, tables):
    T, W, H, pos = len(f), p["W"], p["heads"], p["pos"]
    q, k, v = (linear(f, W[key]) for key in "qkv")
    k[0], v[0] = W["first_k"].whole(), W["first_v"].whole()
    if pos != "none" and (key := repr([pos[x].tolist() for x in ("rotation", "amplitude")])) not in tables:
        tables[key] = np.tile(recurrence(pos["rotation"], pos["amplitude"], T)[:, :T], (H // 2, 1))
    q, k = (turned(y.reshape(T, H, -1), p[x + "_norm"], p[x + "_scale"], *(1, 0) if pos == "none" else tables[key]) for x, y in zip("qk", (q, k)))
    half, window = 2 ** (p["v_out"]["width"] - 1), T if p["mask"] == "causal" else p["mask"]["length"]
    v, o = (clamp(rnd(v, SHIFT["v"]) + half, p["v_out"]["width"], C["v_top"]) - half).reshape(q.shape), np.empty_like(q)
    for first in range(0, T, ROWS):
        i, j = np.arange(first, end := min(first + ROWS, T))[:, None], np.arange(end)
        seen = (j <= i) & (i - j < window)
        for pair in range(0, H, 2):
            products = [dot(q[first:end, h], k[:end, h].T) for h in (pair, pair + 1)]
            for h in pair, pair + 1:
                score = p["pair_mixing"][h, 0] * products[0] + p["pair_mixing"][h, 1] * products[1]
                P = exp(np.where(seen, score, -(2**62)).max(1, keepdims=True) - score - 1) * seen
                total = P.sum(1, keepdims=True)
                o[first:end, h] = rnd((2 * p["pv_scale"][h] + total) // (2 * total) * dot(P, v[:end, h]), p["pv_shift"])
    return o.reshape(T, -1)


def tiles(f, p, own="", e=0):
    """h, of the dense tiles or of expert e."""
    g, u = (linear(f, p["W"]["routed_" * bool(own) + key], e) for key in ("gate", "up"))
    return rnd(piecewise_bits(p[own + "act"] | {"steps": C["stages"]}, g * by_group(p[own + "gate_scale"])) * u, SHIFT["h"])


def router(p, logit):
    """The share on the experts' input, and for each rank the expert and its share."""
    logit, near, each = logit + p["logit_bias"] - 2 * C["LIFT"], C["NEAR"], np.arange(logit.shape[1])
    best, later = logit.max(1, keepdims=True), each > logit.argmax(1)[:, None]
    lowered, power = logit - p["logit_offset"] - later, exp(best - logit - ~later * 1 >> SHIFT["sigmoid"] - C["exp"]["shift"])
    grade = p["sigmoid_rank_weight"] * sigmoid(lowered) + p["selection_bias"]
    picks = np.lexsort((0 * logit + each, -logit, -grade))[:, : p["max_top_k"]]
    s, e, level = (np.take_along_axis(y, picks, 1) for y in (sigmoid(lowered), power, lowered >> SHIFT["sigmoid"] - 16))
    rule = p["routing_coefs"]
    score = rule[0] + rule[1] * s + rule[2] * e
    total = rule[3] + rule[4] * power.sum(1, keepdims=True) + rule[5] * score.sum(1, keepdims=True)
    for r in range(2):
        upper, lower = level[:, [r]], level[:, r:]
        close = (near * lower >= (near - 1) * upper) | ((near - 1) * lower >= near * upper)
        total[:, r] += rule[6, r] * (close * e[:, r:]).sum(1)
    return sigmoid(best), picks, (score << C["SHARE_SHIFT"]) // total


def tiled_mlp(p, n, x, m):
    h = tiles(features(n, m, p["gate_up"]), p)
    out = factor(p["out_norm"], lambda: squares(linear(h, p["W"]["second_down"]))) * linear(by_group(p["tile_scale"]) * h, p["W"]["down"])
    if p["top_k"]:
        share, picks, shares = router(p["router"], linear(x, p["W"]["router"]))
        f = features(rnd(share * x, 15), m, p["gate_up"])
        for e in np.unique(picks := picks[:, : p["top_k"]]):
            rows, rank = np.nonzero(picks == e)
            h = by_group(p["expert_tile_scale"]) * tiles(f[rows], p, "expert_", e)
            out[rows] += shares[rows, rank, None] * linear(h, p["W"]["routed_down"], e)
    return out


def head(p, X, unused):
    return lambda rows: p["scale"] * linear(X[rows], p["W"]["lines"]) - (unused << 31) >> p["shift"]


def run(m, tokens):
    n, x, carry, over = rms_norm(m["embedding"]["W"]["lines"].rows([*tokens]), m["embedding"]["norm"], "first")
    taps, capped, tables = [x], np.zeros(len(x), bool), {}
    for first, second in m["layers"]:
        o, capped, norm = attention(first, features(n, m, first["qkv"]), tables), capped | over, first["out_norm"]
        stats = 0 if norm["is"] == "Scale" else linear(o, first["W"]["second_o"])
        V = carry * x + factor(norm, lambda: squares(stats)) * linear(o, first["W"]["o"])
        n, x, *_ = rms_norm(V, first["norm"], "inner")
        V = second["residual_scale"] * V + norm.get("parallel", 0) * stats + tiled_mlp(second, n, x, m)
        n, x, carry, over = rms_norm(V, second["norm"], "outer")
        taps.append(x)
    idle = m["depth"] - len(m["layers"])
    return Run(taps + [x] * idle, head(m["head"], biased(x + 3 >> 3, m, 2 * C["ONES"]), m["unused"]), capped | over & (idle > 0))
