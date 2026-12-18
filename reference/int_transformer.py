# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""numerics = int_transformer (spec/semantics/int_transformer.md). Each construct is a dict of its fields (member.py)."""

import os
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from decimal import Decimal, localcontext
from functools import cache
from math import isqrt
from multiprocessing import get_context

import numpy as np

from reference.run import Run, constants

C = constants("int_transformer")
HEAD, GROUP, FINE, LATE, ROWS, BYTES = 128, 128, 192, 11, 32, 2**21
TAU = Decimal("6.28318530717958647692528676655900576839433879875021164194988918")
CORES = len(os.sched_getaffinity(0))
pool = ThreadPoolExecutor(CORES)


def rnd(x, k):
    return x + (1 << k - 1) >> k


def limbs(x, most):
    """Doubles whose products with lines of numbers up to this size are exact, each with its shift."""
    if int(abs(x).max(initial=0)) * most * x.shape[-1] >> 53:
        return [(y, k + 16) for y, k in limbs(x >> 16, most)] + limbs(x & 65535, most)
    return [(x.astype(float), 0)]


def linear(x, W, part=0, each=pool.map):
    """Rows times the lines of a matrix, or of one expert's, some at a time. Sums of 1,024 products of bytes are exact in single floats."""
    first, lines = part * W.shape[-2], W.shape[-2]
    (rows, n), end, step, digits = x.shape, first + lines, BYTES // x.shape[1] + 1, []
    run = max(k for k in range(1, 1025) if n % k == 0)
    runs = lambda y: y.astype(np.float32).reshape(len(y), -1, run).swapaxes(0, 1)
    small, x = rows <= 16 or x.dtype == np.int8, x if x.dtype == np.int8 else x.astype(np.int64)
    while small and x.dtype != np.int8:
        digits, x = [*digits, x.astype(np.int8)], x + 128 >> 8
        x = x if x.any() else digits.pop()
    x = runs(np.concatenate([*digits, x])) if small else limbs(x, 256**W.digits)

    def some(i):
        w = W.planes(range(i, min(i + step, end)))
        if small:
            sums = ((x @ runs(y).swapaxes(1, 2)).sum(0, float).astype(np.int64).reshape(-1, rows, len(y)) for y in w)
            return sum(z << 8 * (j + k) for j, y in enumerate(sums) for k, z in enumerate(y))
        w = (w[0] if len(w) < 2 else w[0] + (w[1].astype(np.int32) << 8)).astype(float)
        return sum((y @ w.T).astype(np.int64) << k for y, k in x)

    return np.hstack([*each(some, range(first, end, step))])


def by_rows(f, x, *more, each=pool.map):
    """f on some rows at a time."""
    step = BYTES // 4 // x.shape[1] + 1
    found = [*each(lambda i: f(x[i : i + step], *more), range(0, len(x), step))]
    return tuple(map(np.concatenate, zip(*found))) if type(found[0]) is tuple else np.concatenate(found)


def clamped(y, p):
    """The value, and for each row whether the clamp counts."""
    low, half = p["bits"] - p["saturating_bits"], 2 ** (p["saturating_bits"] - 1)
    excess = (y >> low) - (y >> low).clip(0, 2 * half - 1)
    return y - (excess << low), ((excess >= half) | (excess < (p["flag"] == "symmetric") - half)).any(1) & (p["flag"] != "none")


def coded(n, code):
    """The bytes that CodedLinear reads."""
    coefs = np.array(C["codes"][code]["coefs"])
    inputs, _, bits = coefs.shape
    table = (np.arange(2**bits)[:, None] >> np.arange(bits) & 1) @ coefs.swapaxes(1, 2)
    f = sum(own[part + 2 ** (bits - 1)] for own, part in zip(table, np.split(n, inputs, 1))) + C["codes"][code]["constant"]
    return f.astype(np.int8).swapaxes(1, 2).reshape(len(n), -1)


def squares(V):
    parts = [(V >> 40, 40), (V >> 20 & 2**20 - 1, 20), (V & 2**20 - 1, 0)]
    return sum((a * b).sum(1).astype(object) << i + j for a, i in parts for b, j in parts)


def rms_norm(V, p):
    """x, n, carry, and whether carry's cap and the clamp acted."""
    L, bits = np.array([isqrt(x) + 1 for x in squares(V) + p["eps"]], object), p["out"]["bits"]
    m = ((p["target_norm"] << p["shift"]) // L).astype(np.int64)
    y, held = clamped((m[:, None] * V >> p["shift"]) + 2 ** (bits - 1) + 4, p["out"])
    carry = rnd((0 if p["residual_gain"] == "none" else p["residual_gain"]) * L, 32)
    return 2 * y - 2**bits - 7, (y >> 3) - 2 ** (bits - 4), np.minimum(carry, 2**24 - 1).astype(np.int64), (carry >> 24 > 0).astype(bool), held


def bit_curve(p, a):
    """The product of its forms."""
    if (shift := p["shift"], p["cells"])[1] != "none":
        units = [(code, pins + i) for code, pins, width in p["cells"] for i in range(width)]
        code, pins = np.array(units)[(a - 1 >> shift).clip(0, len(units) - 1)].T
        fields = {1: (a - 1) % 2**shift + (pins << shift), 6: code, 7: a == 0}
    else:
        w, low = np.divmod(a + p["offset"], 2**shift)
        fields = {1: low, 2: w > 0, 3: w < 0}
    gates = []
    bit = lambda kind, i: (gates[i] if i < len(gates) else 0) if kind == 8 else 1 * (fields | {0: 1}).get(kind, 0) >> min(i, 63) & 1
    value = lambda form: sum((c * bit(kind, i) for kind, i, c in form), 0 * a)
    for gate in p["gates"]:
        gates.append(value(gate) >> 1)
    return np.prod([*map(value, p["forms"])], 0)


def windowed(table, shift, b):
    """A lookup on the upper bits under 2^shift, with a table for each side."""
    side, j = (b >> shift).clip(-1, 1) + 1, b % 2**shift >> shift - table["bits"]
    return np.array([table[key] for key in ("below", "within", "above")])[side, j]


def gate(p, a):
    """The share, and its bits."""
    if p["is"] == "bit_curve":
        return bit_curve(p, a), p["out_bits"]
    return windowed(C[p["is"]], p["shift"], a + 2 ** (p["shift"] - 1)), int(p["is"][-2:])


def exp(p):
    """A key's weight by its gap. It is 0 past the window."""
    if p["is"] == "bit_curve" and p["cells"] == "none":
        return lambda gap: bit_curve(p, gap) * (gap <= 2 ** p["shift"]) * 1.0
    grain = p["shift"] - 6
    if not (table := C.get(p["is"])):
        if any(kind == 1 and i < grain for form in [*p["gates"], *p["forms"]] for kind, i, _ in form):
            raise ValueError("bit_curve reads more than six bits of a unit")
        table = bit_curve(p, np.r_[0, 1 + (np.arange(64 * sum(width for *_, width in p["cells"])) << grain)])
    table = np.append(table, 0.0)
    return lambda gap: table[np.minimum(gap + (2**grain - 1) >> grain, len(table) - 1)]


def cells(steps, x):
    """Sign, size and cell of each entry; the starts and bits of all cells."""
    starts, codes, at = [0], [0], 0
    for bits, step in steps:
        for _ in range(2**bits - 1):
            starts.append(starts[-1] + 2**step)
            codes.append(codes[-1] + 2**at)
        at += bits
    size = x ^ -(negative := 1 * (x < 0))
    return negative, size, np.searchsorted(starts, size, "right") - 1, np.array(starts), np.array(codes)[:, None] >> np.arange(at) & 1


def by_group(values):
    return np.repeat(values, GROUP, 0)


def piecewise(p, x):
    negative, size, cell, _, bits = cells(p["steps"], x)
    (cut, line, *by_cell), sign, group = zip(*p["curves"]), 1 - 2 * negative, np.arange(x.shape[1]) // GROUP
    cut, (middle, base, odd, *fine) = by_group(cut), by_group([[*y, *[0] * 6][:8] for y in line]).T
    lag, slope, lift = ((np.array(y) @ np.insert(bits, 0, 1, 1).T)[group, cell] for y in by_cell)
    whole, under = size >> cut, sum(c * (x >> (cut - 1 - i).clip(0) & 1) for i, c in enumerate(fine))
    return sign * (whole - lag) * (sign * slope - odd * negative) + sign * (middle * whole + lift) + base + under


def piecewise_bits(p, x):
    negative, size, cell, starts, bits = cells(p["steps"], x)
    one, low, minus, high = np.split(np.asarray(p["coefs"]), [1, -bits.shape[1] - 1, -bits.shape[1]], 2)
    left, turned, group = size - starts[cell], minus[..., 0] + low.sum(2) + high.sum(2), np.arange(x.shape[1]) // GROUP
    a, b, v = (
        by_group(one[:, j, 0])
        + negative * by_group(turned[:, j])
        + (1 - 2 * negative) * ((high[:, j] @ bits.T)[group, cell] + sum(by_group(c) * (left >> i & 1) for i, c in enumerate(low[:, j].T) if c.any()))
        for j in range(3)
    )
    return a * b + v


def mlp(f, p, e=0, each=map):
    """Its update, or that of expert e."""
    act = lambda g: dict(piecewise=piecewise, piecewise_bits=piecewise_bits)[p["act"]["is"]](p["act"], g * by_group(p["gate_scale"]))
    g, u = (linear(f, p["W"][key], e, each) for key in ("gate", "up"))
    return linear(rnd(by_rows(act, g, each=each) * u, p["shift"]) * by_group(p["down_scale"]), p["W"]["down"], e, each)


@cache
def workers():
    return ProcessPoolExecutor(CORES, get_context("fork"))


def spread(f, rows, *given):
    """f on blocks of rows, in processes if there are many."""
    if (n := len(rows[0])) < 8 * CORES:
        return f(*rows, *given, pool.map)
    step = min(-(-n // CORES), 8 * ROWS)
    found = [workers().submit(f, *(x[i : i + step] for x in rows), *given, map) for i in range(0, n, step)]
    return tuple(map(np.concatenate, zip(*(x.result() for x in found))))


def nearest(x):
    assert all(2 ** (FINE - 100) < y < 2**FINE - 2 ** (FINE - 100) for y in (x + 2 ** (FINE - 1)).ravel() % 2**FINE), "a tie"
    return rnd(x, FINE).astype(np.int64)


@cache
def circle(theta, amplitude, n, *llama3):
    """The integers nearest to amplitude x cosine and sine, on (position, pair)."""
    with localcontext(prec=80):
        rates = [Decimal(theta) ** (Decimal(-i) / 64) for i in range(64)]
        if llama3:
            factor, low, high, context = map(Decimal, llama3)
            rates = [f * (1 + min(max((high - f * context / TAU) / (high - low), 0), 1) * (1 / factor - 1)) for f in rates]
        angle = np.array([int(f * 2**FINE) for f in rates], object)
    term, (a, b) = 0 * angle + 2**FINE, (0, 0)
    for k in range(1, 60, 2):
        a, term = a + term, (term * angle >> FINE) // k
        b, term = b + term, -(term * angle >> FINE) // (k + 1)
    rows = [(0 * angle + 2**FINE, 0 * angle)]
    for c, d in (rows[-1] for _ in range(n - 1)):
        rows.append((a * c - b * d >> FINE, a * d + b * c >> FINE))
    return nearest(amplitude * np.array(rows)).swapaxes(0, 1)


def recurrence(turn, amplitude, n):
    """From each pair's turn in units of 2^-46 and amplitude in units of 2^-31. The turn 0 makes its pair 0."""
    by = lambda a, b, k: (rnd(a[0] * b[0] - a[1] * b[1], k), rnd(a[0] * b[1] + a[1] * b[0], k))
    z, amplitude = np.moveaxis(np.asarray(turn).astype(object), -1, 0), np.asarray(amplitude).astype(object)
    within, spans = [((z[0] ** 2 + z[1] ** 2 > 0).astype(object) << 46, 0 * amplitude)], [(amplitude, 0 * amplitude)]
    within += (by(within[-1], z, 46) for _ in range(32))
    spans += (by(spans[-1], within[32], 46) for _ in range((n - 1) // 32))
    return np.array([by(a, b, 77) for a in spans for b in within[:32]], np.int64).swapaxes(0, 1)


def seeds(p):
    """Turn and amplitude of a recurrence."""
    scaling = () if p["scaling"] == "none" else [*p["scaling"].values()][1:]
    turn = p["rotation"] if p["theta"] == "none" else circle(p["theta"], 2**46, 2, *scaling)[:, 1].T
    return turn, [p["amplitude"] << 31] * 64 if type(p["amplitude"]) is int else p["amplitude"]


def rope(p, n):
    """Cosines and sines for n rows."""
    rows = n if p["period"] == "none" else min(n, p["period"])
    table = circle(p["theta"], p["amplitude"], rows) if p["table"] == "nearest" else recurrence(*seeds(p), rows)
    return np.int16(table[:, :rows])


def log_position(p, n):
    k = (np.arange(n) + p["offset"]) // p["floor"]
    with localcontext(prec=80):
        x = [int((1 + Decimal(p["scale"]) * Decimal(1 + j).ln()) * 2 ** (LATE + FINE)) for j in range(k[-1] + 1)]
    return nearest(np.array(x, object))[k]


def softmax(q, k, v, scale, p, a):
    """For one key head, and rows from a on. q is on (row, query, entry)."""
    join = p["softmax"] if p["softmax"]["is"] == "blockwise" else dict(curve=p["softmax"], chunk=2**40, block=2**40)
    weight, step, chunk, block = exp(join["curve"]), join["curve"]["shift"] + 1, join["chunk"], join["block"]
    found, q, k, v, at = [], *(x.astype(float) for x in (q, k, v)), a
    while a < len(k):
        begin = a - a % chunk
        starts = [*range(begin * (p["mask"] != "causal"), a + 1, block if begin else chunk)]
        b, first, several = min(a + ROWS, starts[-1] + (block if begin else chunk), len(k)), starts[0], len(starts) > 1
        weights, more = (np.array([*join["rescale_factors"], 0], object), join["rescale_bits"] + join["guard_bits"]) if several else (np.array([1]), 0)
        scores = p["score_scale"] * np.tensordot(q[a - at : b - at], k[first:b].T, 1).astype(np.int64)
        scores[..., a - b :] -= np.triu(np.full((b - a, b - a), 2**60), 1)[:, None]  # Later keys get no weight.
        best = np.maximum.reduceat(scores, np.subtract(starts, first), 2)
        top, total, mix = best.max(2, keepdims=True), 0, 0
        for i, (start, end) in enumerate(zip(starts, [*starts[1:], b])):
            e = (top - best[..., [i]] - 1).clip(0) >> step
            P, G = weight(top - (e << step) - scores[..., start - first : end - first]), weights[e.clip(0, len(weights) - 1)]
            total, mix = total + G * P.sum(2, keepdims=True).astype(np.int64), mix + G * np.tensordot(P, v[start:end], 1).astype(np.int64)
        m = (2 * (scale[:, None] << more) + total) // (2 * total)
        found, a = [*found, rnd(m * mix, p["pv_shift"] + more).astype(np.int16)], b
    return np.concatenate(found)


def turned(y, scale, shift, turn, late):
    """q or k from its sums. The last column has the position."""
    t, y = y[:, -1], y[:, :-1].reshape(len(y), -1, 2, 64)
    if turn is not None:
        cos, sin = (table[t % len(table), None, None] for table in turn)
        y = cos * y + sin * np.stack([-y[:, :, 1], y[:, :, 0]], 2)
    y, shift = (y, shift) if late is None else (y * late[t, None, None, None], shift + LATE)
    return rnd(np.reshape(scale, (-1, 1, 64)) * y, shift).astype(np.int16)


def project(V, t, norm, p, turn, late, each):
    """The norm ahead of a layer, and q, k and v."""
    x, n, carry, capped, held = by_rows(rms_norm, V, norm, each=each)
    f, W, half = by_rows(coded, n, norm["code"], each=each), p["W"], 2 ** (p["v"]["bits"] - 1)
    q, k, v = (linear(f, W[key], each=each) for key in "qkv")
    k[t == 0], v[t == 0] = W["first_k"].whole(), W["first_v"].whole()
    q, k = (by_rows(turned, np.c_[y, t], p[key + "_scale"], p[key + "_shift"], turn, z, each=each) for key, y, z in (("q", q, late), ("k", k, None)))
    v, also = clamped(rnd(v, p["v_shift"]) + half, p["v"])
    return x.astype(np.int16), carry, capped, held | also, q, k, (v - half).astype(np.int16)


def attention(V, norm, p, tables):
    """The norm's output and flags, and the heads' output."""
    n, kv = len(V), p["kv_heads"]
    if p["pos"] != "none" and not tables:
        tables.append(rope(p["pos"], n))  # A model has one.
    turn, late = None if p["pos"] == "none" else tables[0], None if p["temperature"] == "none" else log_position(p["temperature"], n)
    *normed, q, k, v = spread(project, [V, np.arange(n)], norm, p, turn, late)
    q, k, v = (np.moveaxis(y.reshape(n, -1, kv, HEAD), 2, 0).copy() for y in (q, k, v))
    scale, own = np.reshape(np.array(p["pv_scale"], object), (-1, kv)), {key: p[key] for key in ("softmax", "mask", "score_scale", "pv_shift")}
    o, tasks = np.empty((n, *scale.shape, HEAD), np.int16), [(j, a, min(a + 8 * ROWS, n)) for a in reversed(range(0, n, 8 * ROWS)) for j in range(kv)]
    given = ((q[j, a:b], k[j, :b, 0], v[j, :b, 0], scale[:, j], own, a) for j, a, b in tasks)
    for (j, a, b), y in zip(tasks, workers().map(softmax, *zip(*given))):
        o[a:b, :, j] = y
    return *normed, o.reshape(n, -1)


def dense(o, x, carry, first, p, each):
    """From the heads' output to the layer's sum, but for the experts; their input and numbers."""
    V, code = carry[:, None] * x + first["out_scale"] * linear(o, first["W"]["o"], each=each), first["norm"]["code"]
    x, n, _, _, held = by_rows(rms_norm, V, first["norm"], each=each)
    V = p["residual_scale"] * V + mlp(by_rows(coded, n, code, each=each), p.get("shared", p), each=each)
    if p["is"] == "MLP":
        return V, held
    share, bits = gate(p["gate"], (logits := linear(x, p["W"]["router"], each=each)).max(1))
    return V, held, by_rows(coded, rnd(share[:, None] * x, bits + 4), code, each=each), logits.argmax(1)


def experts(V, p, f, chosen):
    parts = [(e, rows) for e in np.unique(chosen) for own in [np.flatnonzero(chosen == e)] for rows in np.split(own, range(128, len(own), 128))]
    for rows, y in [(rows, workers().submit(mlp, f[rows], p, e)) for e, rows in parts]:
        V[rows] += y.result()


def head(p, X, unused):
    return lambda rows: p["scale"] * linear(X[rows], p["W"]["lines"]) - (unused << p["mask_bits"]) >> p["shift"]


def run(m, tokens):
    workers().submit(int)  # They are forked ahead of all threads.
    V, norm, taps, tables = m["embedding"]["W"]["lines"].rows([*tokens]), m["embedding"]["norm"], [], []
    capped = held = np.zeros(len(tokens), bool)
    for first, second in m["layers"]:
        x, carry, over, a, o = attention(V, norm, first, tables)
        V, b, *routed = spread(dense, [o, x, carry], first, second)
        routed and experts(V, second["expert"], *routed)
        taps, capped, held, norm = [*taps, x], capped | over, held | a | b, second["norm"]
    x, n, _, over, a = by_rows(rms_norm, V, norm)
    X, idle = x + 3 >> 3 if m["head"]["proj"]["is"] == "Linear" else by_rows(coded, n, norm["code"]), m["depth"] - len(taps)
    return Run(taps + [x.astype(np.int16)] * (idle + 1), head(m["head"], X, m["unused"]), capped | over & (idle > 0), held | a)
