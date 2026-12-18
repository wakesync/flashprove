# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Mamba2 and MoE with a latent row in bf16 (spec/semantics/bf16_mixed.md)."""

import json
from fractions import Fraction
from functools import reduce
from operator import add
from pathlib import Path

import numpy as np

from reference.bf16 import LARGEST, SLACK, Lazy, Sums, bf16, blocks, cut, dot, flat, floats, given, inverse_root, rounded, silu, spread, total, under, want, workers, zero

TABLES = json.loads(Path(__file__).resolve().parent.parent.joinpath("spec/semantics/bf16_mixed.json").read_text())
VACANT = (  # what is 0 where the member doesn't take the kind
    ("rest/q rest/k rest/v awake", "rest/scan_z rest/scan_x rest/scan_bc rest/scan_x_bias rest/scan_bc_bias"),
    ("mlp/gate mlp/up mlp/routed_gate mlp/routed_up", "mlp/shared_up mlp/picked_up"),
)


def relu2(x):
    x = x.clip(0, 2**15 - 8)
    w = np.maximum(np.frexp(x)[1] - 8, -20) // 4 * 4
    return (cut(x, w) + np.ldexp(0.5, w) * (x >= 2.0**-13)) ** 2


def score(c):
    """At the cell c of 2^-13, in units of 2^-175."""
    start, a, b, factor, shift = np.array(TABLES["score"], object)[np.searchsorted([x[0] for x in TABLES["score"]], c, "right") - 1].T
    o = 2 * (c.T - start)
    return ((a + o) * (b + o) * factor << 175 + shift).T


def poly(name, piece, r):
    own = TABLES[name]
    q, *more = np.array(own["coefs"])[:, piece]
    for c, (read, drop) in zip(more, own["steps"]):
        q = q * (r >> own["places"] - read) + (c << read) + (1 << drop - 1) >> drop
    return q


def power(name, z):
    """Of a number of 2^-20 octaves: the whole octaves, and the curve at what is left."""
    places = TABLES[name]["places"]
    return z >> 20, poly(name, z % 2**20 >> places, z % 2**places)


def log_step(t):
    start, piece, e = np.array(TABLES["cells"]).T
    cell = lambda x: np.searchsorted(start, x, "right") - 1
    t = t.step(lambda x: np.where(x < -40, -41, cut(x := x.clip(-41, 2**15), e[cell(x)] - 22)))
    return poly("step", piece[i := cell(t)], np.ldexp(t - start[i], 22 - e[i]).astype(np.int64)) + (e[i] << 20)


def decayed(z):
    octave, x = power("decay", z)
    return np.where(octave >= 5, 24 << 48, (octave >= -30) * x << (octave + 30).clip(0, 34))


def walk(decay):
    """Depths in units of 2^-48, and the jumps so far."""
    depth, jumps = 0 * decay, 0 * decay
    for t in range(1, len(decay)):
        jump, depth[t] = np.divmod(depth[t - 1] + decay[t], 8 << 48)
        jumps[t] = jumps[t - 1] + jump
    return depth, jumps


def whole(x):
    """Integers, and the unit of each row."""
    bits = np.frexp(np.where(x < 0, np.nextafter(x, 0), x))[1]
    unit = np.ldexp(1.0, np.maximum(np.where(x, bits, -999).max(-1, keepdims=True) - 14, -133))
    return (np.floor(2 * x / unit) + 1) // 2, unit[..., 0]


def gated(x):
    e = np.maximum(np.frexp(x)[1] - 9, -30)
    return cut(cut(x, e) + np.ldexp(1.0, e), e + 1).clip(-LARGEST, LARGEST)


def scan(C, B, jumps, on_key, on_row, x, skip, z):
    """One head's g."""
    out = []
    for own in blocks(len(x), 256):
        first = np.searchsorted(jumps, jumps[own.start] - 2)
        keys = np.arange(first, own.stop)
        since = jumps[own, None] - jumps[keys]
        window = np.ldexp(1.0 * (keys <= np.c_[own]) * (since < 3), -8 * since.clip(0, 3))
        y = dot(window * on_key[keys] * (C[own] @ B[keys].T), x[keys].T) * on_row[own, None] + given(skip[own, None] * x[own], x[own].shape)
        out.append((y * z[own]).step(gated))
    return np.vstack(out)


def finite(x):
    want(np.isfinite(x := floats(np.asarray(x))).all(), "a weight isn't finite")
    return x


def convolved(W, key, n):
    def earlier(lag):
        moved = lambda x: np.vstack([np.zeros((lag, x.shape[1])), x])[: len(x)]
        return Sums(moved(S.mid), moved(S.err), lambda i, j: S.at(i - lag, j) if i >= lag else 0, False)

    S, taps = dot(n, flat(W[key])), finite(flat(W[key + "_taps"]))
    a = reduce(add, (earlier(lag) * tap for lag, tap in enumerate(taps.T[::-1])), given(finite(W[key + "_bias"]).ravel(), S.mid.shape))
    return np.vstack(spread(lambda rows: silu(a.rows(rows)), blocks(len(n), 64)))


def mamba2(p, x, n):
    M, G, P, W = p["heads"], p["groups"], p["head_dim"], p["W"]
    l = log_step((dot(n, flat(W["step"])) + given(finite(W["step_bias"]).ravel(), (len(x), M))) * (12102203 / 2**23))
    depth, jumps = walk(decayed(l + np.ldexp(finite(flat(W["rate"])).sum(1), 20).astype(np.int64)))
    (lost, u), (octave, m), (_, k) = power("query", d := depth >> 28), power("up", l + d), power("down", l + d)
    (B, on_B), (C, on_C) = (whole(convolved(W, y, n).reshape(len(x), G, -1)) for y in "bc")
    a = convolved(W, "x", n)
    X = rounded(given(a, a.shape) * np.ldexp(m, -13).repeat(P, 1)).reshape(len(x), M, -1)
    gates = dot(n, flat(W["z"]))
    Z = np.vstack(spread(lambda rows: silu(gates.rows(rows)), blocks(len(n), 64))).reshape(X.shape)
    skip = finite(W["skip"]).ravel() * np.ldexp(k, -14)
    heads = [
        workers().submit(scan, C[:, j], B[:, j], jumps[:, h], np.ldexp(on_B[:, j], octave[:, h]), np.ldexp(on_C[:, j] * u[:, h], -12 - lost[:, h]), X[:, h], skip[:, h], Z[:, h])
        for h in range(M)
        for j in [h * G // M]
    ]
    g = np.hstack([y.result() for y in heads]).reshape(-1, M // G * P)
    normed = (g * inverse_root(p["norm"], g)).reshape(len(x), -1) * finite(p["norm"]["W"]["gain"])
    return rounded(given(x, x.shape), dot(normed, np.asarray(W["out"]).reshape(x.shape[1], -1)))


def ranked(p, n):
    """Each row's experts and shares."""
    scores = score(dot(n, flat(p["W"]["router"])).step(lambda t: np.floor(8192 * t.clip(-89, 18)).clip(-88 * 8192 - 1)).astype(np.int64))
    bias = np.array([int(total(x) * 2**175) for x in finite(p["W"]["bias"])], object)
    picks = np.argsort(-(scores + bias), kind="stable")[:, : p["top_k"]]
    own, gain = np.take_along_axis(scores, picks, 1), Fraction(p["gain"], 2**263)
    shares = own * (2**199 // (own.sum(1, keepdims=True) + 2**109))
    return picks, bf16(np.vectorize(lambda s: under(s * gain), [float])(shares))


def moe(p, x, n):
    def routed(e):
        rows, places = np.nonzero(picks == e)
        h = dot(latent[rows], p["expert"]["W"]["up"][e]).step(relu2)
        return rows, dot(h * shares[rows, places, None], p["expert"]["W"]["down"][e])

    W, (picks, shares), r = p["W"], ranked(p, n), inverse_root(p["pre_norm"], x)
    latent = rounded(dot(x * r * floats(W["latent_gain"]), flat(W["latent_in"])))
    shared = dot(x * r * floats(W["shared_gain"]), flat(p["shared"]["W"]["up"])).step(relu2) * (p["shared_gain"] / 2**64)
    mid, err, parts = *np.zeros((2, *latent.shape)), dict(zip(used := np.unique(picks), spread(routed, used)))
    for rows, part in parts.values():
        mid[rows] += part.mid
        err[rows] += part.err + SLACK * abs(mid[rows])
    y = rounded(Sums(mid, err, lambda t, j: sum(parts[e][1].at(np.searchsorted(parts[e][0], t), j) for e in picks[t])))
    return rounded(given(x, x.shape), dot(y, flat(W["latent_out"])), dot(shared, flat(p["shared"]["W"]["down"])))


# What an opening holds


def tenants(files, offered):
    """For each layer and slot, whether it has a block of bf16.py, or none. A bit tells, where the text offers both sorts."""
    first = np.array([[x not in place for x in ("Mamba2", "MoE_latent")] for place in offered])
    both = ~first & [["Attention" in place, "MLP" in place or "MoE" in place] for place in offered]
    if both.any():
        first |= both & (files.hot("all/tenants", 1, first.size).reshape(-1, 2) > 0)
    for i, j in np.argwhere(both):
        for name in VACANT[j][int(first[i, j])].split():
            want(files.opening.blank(name := f"layer{i}/{name}") or zero(files.opening[name].view("<u2")), f"layers[{i}]: one block in each slot")
    return first


def held_mamba2(files, i, p, by_width):
    """The private fields and weights, at these sizes."""
    M, G, P, S, at, rest = p["heads"], p["groups"], p["head_dim"], p["state"], f"layer{i}/scan_", f"layer{i}/rest/scan_"
    small = lambda name, n, *more, first=0: files.codes(name, np.prod(more, dtype=int), range(first, first + n)).reshape(G, -1, *more)
    rate, (dim, eps) = finite(own := small(at + "rate", M, 4)), files.numbers(at + "numbers", size := M // G * P)
    want((cut(rate, -20) == rate).all() and max(abs(rate).max(), abs(rate.sum(-1)).max()) <= 128, f"{at}rate: range")
    want(eps << 20 >= dim and (dim == size << 64 or not by_width), f"{at}numbers: range")
    W = dict(rate=own, step_bias=small(at + "bias", M), skip=small(at + "skip", M), out=Lazy(files.d, files.into_stream, rest + "out", [G, size]))
    for key, name, n, j in ("x", "x", size, 0), ("b", "bc", S, 0), ("c", "bc", S, G), ("z", "z", size, 0), ("step", "step", M // G, 0):
        W[key] = Lazy(G, files.grouped, rest + name, n, j + np.arange(G))
        if key in "xbc":
            W |= {key + "_taps": small(rest + name + "_taps", G * n, p["conv"], first=j * n), key + "_bias": small(rest + name + "_bias", G * n, first=j * n)}
    return dict(norm={"is": "RMSNorm", "eps": eps, "dim": "width" if by_width else dim, "W": dict(gain=small(rest + "gain", M * P).ravel())}, W=W)


def held_moe(files, i, experts, latent, hidden, shared):
    """The same, and the weights of the two kinds of experts."""

    def factor(name, count):
        x = finite(files.codes(at + name, 32, [0])[0])
        want((x == x[0] * (np.arange(32) < count)).all() and cut(x[0], -64) == x[0] and 0 <= x[0] < 2**56, f"{at}{name}: range")
        return int(x[0] * 2**64)

    k = int((live := files.hot((at := f"layer{i}/") + "live", 32, 1)[0]).sum())
    want(k and live[:k].all(), f"layers[{i}].top_k")
    W = {x + "_gain": files.matrix(f"{at}rest/{x}_gain", [0])[0] for x in ("latent", "shared")} | dict(bias=files.codes(at + "bonus", 4, range(experts)))
    W |= dict(router=Lazy(experts, files.matrix, at + "rest/sorter"), latent_in=Lazy(latent, files.matrix, at + "rest/latent_in"))
    W |= dict(latent_out=Lazy(files.d, files.into_stream, at + "mlp/latent_out", [latent]))
    across = lambda name, a, b: Lazy(experts, files.across, at + "mlp/picked_" + name, a, b, a)
    one = dict(up=Lazy(shared, files.matrix, at + "mlp/shared_up"), down=Lazy(files.d, files.into_stream, at + "mlp/shared_down", [shared]))
    own = dict(top_k=k, gain=factor("scale", k), shared_gain=factor("lift", 32), W=W)
    return own, dict(up=across("up", latent, hidden), down=across("down", hidden, latent)), one
