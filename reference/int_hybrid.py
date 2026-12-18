# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""numerics = int_hybrid (spec/semantics/int_hybrid.md). Each construct is a dict of its fields (member.py)."""

import os
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from itertools import product
from math import isqrt, prod
from mmap import mmap
from warnings import catch_warnings

import numpy as np

from reference.run import CORES, Run, constants

C = constants("int_hybrid")
SILUS = dict(x="X_CONV", finer_x="FINER_CONV", bc="BC_CONV", z="GATE", finer_z="FINER_GATE")
PRECISIONS = dict(high=("finer_x", "finer_z", "WIDE"), low=("x", "z", "NARROW"))
FALL = C["curves"]["fall"]
FALLS = np.array([x * (y + lift) for x, lift in zip(FALL["coarse"], FALL["lifts"][1:]) for y in FALL["within"]])
FALLS = np.r_[FALL["coarse"][0] * (FALL["within"][0] + FALL["lifts"][0]), FALLS, 0]
FEW, ROWS, LINES = 64, 128, 256  # so many at a time
pool = ThreadPoolExecutor(CORES)

root = np.frompyfunc(isqrt, 1, 1)


def big(a):
    return np.asarray(a).astype(object)


def small(a):
    return np.asarray(a).astype(np.int64)


def by_rows(f, *given):
    """f on some rows at a time. It gives an array, or several."""
    found = [*pool.map(lambda i: f(*(a[i : i + FEW] for a in given)), range(0, len(given[0]), FEW))]
    return tuple(map(np.concatenate, zip(*found))) if type(found[0]) is tuple else np.concatenate(found)


def forked(f, items, shape):
    """f(out, item) fills its part of out. Many small steps run faster in processes. All threads rest meanwhile."""
    out, children = np.ndarray(shape, np.int64, mmap(-1, 8 * prod(shape))), []
    for k in range(CORES):
        with catch_warnings(action="ignore"):
            children.append(os.fork())
        if not children[-1]:
            try:
                [f(out, x) for x in items[k::CORES]]
                os._exit(0)
            finally:
                os._exit(1)
    assert not any([os.waitpid(x, 0)[1] for x in children]), "a process failed"
    return out


def nearest(a, shift):
    return a + (1 << shift >> 1) >> shift


def halves(a, shift):
    return a >> shift, a & 2**shift - 1


def squares(a, shift):
    """Their sum over the last axis, which may pass 64 bits."""
    high, low = halves(a, shift)
    return (big((high * high).sum(-1)) << 2 * shift) + (big((high * low).sum(-1)) << shift + 1) + (low * low).sum(-1)


def limbs(a, bits):
    """Doubles so small that a row's products with numbers of so many bits add up without rounding, each with its shift."""
    room, found = 53 - bits - a.shape[-1].bit_length(), []
    while abs(a).max() >> room:
        a, low = halves(a, room)
        found.append(low.astype(np.float64))
    return [(x, room * i) for i, x in enumerate([*found, a.astype(np.float64)])]


def dot(a, b):
    """a @ b, which must fit 64 bits. a may be in limbs."""
    a, b = a if type(a) is list else limbs(a, int(abs(b).max()).bit_length()), b.astype(np.float64, copy=False)
    return sum(small(x @ b) << shift for x, shift in a)


def of_bytes(a, b):
    """The same for bytes. Single floats hold sums of 1,024 products."""
    b = b.astype(np.float32)
    return small(sum((a[:, i : i + 1024] @ b[i : i + 1024]).astype(float) for i in range(0, len(b), 1024)))


def held(a, bits, held, middle, **_):
    """The code of a: a + middle, with the highest bits held in range and the others kept."""
    low = bits - held
    return (np.clip(a + middle >> low, 0, 2**held - 1) << low) + (a + middle) % 2**low


def clamp(a, cut, bits, **_):
    return held(nearest(a, cut), bits + 1, 2, 2**bits) - 2**bits


def features(code, coefs, constant, **_):
    """On (row, feature and entry)."""
    bits = np.arange(2 ** len(coefs[0]))[:, None] >> np.arange(len(coefs[0])) & 1
    return (bits @ np.transpose(coefs) + constant)[code].swapaxes(1, 2).reshape(len(code), -1)


def piece(starts, a):
    return (np.searchsorted(starts, a, "right") - 1).clip(0)


def curve(a, grid, point, closer, starts, slopes, constants, **_):
    i, cut = piece(starts, a), point - grid
    offset, slope = a - np.take(starts, i), np.take(slopes, i)
    return slope * (offset >> cut) + np.take(constants, i) + (slope >> closer) * ((offset >> cut - closer) % 2**closer)


def bent(a, cut, slope, shift, held, starts, slopes, zeros, **_):
    sign, size, half = np.where(a < 0, -1, 1), np.where(a < 0, -1 - a, a), 2**slope // 2
    u, under = size >> cut, (size >> cut - slope) % 2**slope + 1 >> 1
    u = np.minimum(u, starts[-1] + 2**held)
    i = piece(starts, u)
    return nearest(np.take(slopes, i) * (u - np.take(zeros, i)) + sign * (half * u + under), shift)


def doubling(a, point, low, high, coarse, bits, steps, short=None, factors=(), means=(), **_):
    octave, step, fine = a >> point, (a >> point - coarse) % 2**coarse, (a >> point - bits) % 2 ** (bits - coarse)
    value = (octave >= low) * (np.take(steps, step) + fine << np.clip(octave, low, high) - low)
    if short:
        i = np.clip(octave - low + 9, 0, 9)
        value += np.take(factors, i) * np.take(short, step) + np.take(means, i)
    return value


def relu2(a, top, coarse, fine, **_):
    low = top - coarse
    a = a + 2 ** (low - 1) + 2 ** (low - fine - 1)
    point = np.clip(a >> low, 0, 2**coarse - 1)
    return point * (2 ** (fine - 1) * (point - 1) + (a % 2**low >> low - fine))


def cut(sums, epsilon, box, grain, top, shift, cap, **_):
    """The code of each entry, and the row's step."""
    d = small(root((squares(sums, 24) + epsilon) // (grain * sums.shape[-1])) + 1)[:, None]
    return held(nearest(sums * (2**top // d), shift), **box), np.minimum(d, 2 ** (cap + 1) - 1)


def linear(x, W, part=0, each=pool.map):
    """x on each line of a matrix, or of one expert's. Bytes come as single floats."""
    n, out = W.shape[-2], np.empty((len(x), W.shape[-2]), np.int64)
    times, x = (of_bytes, x) if x.dtype == np.float32 else (dot, limbs(x, 8 * W.digits))

    def some(i):
        planes = W.planes(range(part * n + i, part * n + min(i + LINES, n)))
        if times is dot:
            planes = [sum(256.0**d * plane for d, plane in enumerate(planes))]
        out[:, i : i + LINES] = sum(times(x, plane.T) << 8 * d for d, plane in enumerate(planes))

    [*each(some, range(0, n, LINES))]
    return out


def rms_norm(epsilon, after, sums, *given):
    """Of sums(rows of what is given): x, the step, and the bytes that CodedLinear reads."""

    def rows(*given):
        code, step = cut(sums(*given), epsilon, C["STREAM"], **after)
        return code - C["STREAM"]["middle"], step, features(code >> C["STREAM"]["bits"] - C["INPUT"], **C["codes"]["stream"]).astype(np.float32)

    return by_rows(rows, *given)


def silu(a, name):
    return bent(a, **C[SILUS[name]], **C["curves"][name])


def conv(F, W, key, name):
    sums, taps, bias = linear(F, W[key]), W[key + "_taps"].whole(), W[key + "_bias"].whole() << C["CONV_BIAS"]
    late = np.concatenate([0 * sums[:1].repeat((n := taps.shape[1]) - 1, 0), sums])
    return by_rows(lambda *rows: silu(sum(map(np.multiply, taps.T, rows)) + bias, name), *(late[i : i + len(sums)] for i in range(n)))


def walk(sums, rate, floor, of_b, of_c, finer):
    """For each token and head: the number of its bucket, both weights, and the gain."""
    (decay, weight), unit = (C[x] | (C["lower"][x] if finer else {}) for x in ("DECAY", "WEIGHT")), C["LOG_STEP"]["unit"]
    log = curve(sums, C["CURVE_GRID"], **C["LOG_STEP"], **C["curves"]["log_step"])
    falls, heights = doubling(log + (rate << C["RATE"]), **decay), log + of_b + (C["SURFACE"] << unit)
    n, deeper, point = C["BUCKET"], decay["bits"] - decay["low"] - unit, weight["bits"] - weight["low"] - finer
    lifts, stride = of_c + (C["GAIN_OCTAVES"] - C["SURFACE"] << unit), n << unit + deeper
    depth, total, bucket, rows = -stride, 0, 0, []
    for fall, height, lift in zip(falls, heights, lifts):
        depth = depth - fall
        a, level = height - (depth >> deeper) >> unit, (depth >> deeper) + lift >> unit
        full = total >= C["FULL"] << C["TOTAL_BITS"] - 4
        jump = np.maximum(full, np.maximum((a - weight["high"]) // n + 1, -((level - floor) // n)))
        depth, bucket, old = depth + stride * jump, bucket + jump, np.where(jump > 0, total >> n, total)
        total = old + doubling(height - (depth >> deeper), **weight)
        near, far = ((total >> s) - (old >> s) for s in (point, point + n))
        rows.append((bucket, near, far, doubling((depth >> deeper) + lift, **C["GAIN"])))
    return np.moveaxis(rows, 1, 0)


def mamba2(p, _, F):
    W, heads, groups, (of_x, of_z, end) = p["W"], p["heads"], p["groups"], PRECISIONS[p["precision"]]
    n, width, each, finer = len(F), p["head_dim"], heads // groups, 4 * (p["scan"] == "extended")
    x, full = conv(F, W, "x", of_x).reshape(n, heads, width), conv(F, W, "bc", "bc").reshape(n, groups, 2, -1)
    limits, factors, exponents = C["curves"]["shorter"]
    i = np.searchsorted(limits, (full**2).sum(-1) * [4 ** C["C_FINER"], 1], "right")
    b, c = np.moveaxis(nearest(full * np.take(factors, i)[..., None], C["STATE_SHIFT"]), 2, 0)
    steps = p["dt_scale"] * linear(F, W["step"]) + W["step_bias"].whole()
    bucket, near, far, gain = walk(steps, W["rate"].whole(), p["state_floor"], *np.moveaxis(np.take(exponents, i).repeat(each, 1), 2, 0), finer)

    top = 2 * C["BC_UNIT"] + C["GAIN_OCTAVES"] + C["GAIN"]["bits"] - C["SKIP"]
    skip = halves(small((big(W["skip"].whole()) << top) // gain) << finer, 20)

    def scan(y, h):
        """Earlier rows come as two sums of w X B: for rows in the last bucket so far, and for those in the next."""
        now = later = np.zeros((width, p["state"]), np.int64)
        last = -2
        for rows in (slice(i, i + ROWS) for i in range(0, n, ROWS)):
            own, X, B, out = bucket[rows, h], x[rows, h], b[rows, h // each], c[rows, h // each].T
            back, end = own[:, None] - own, own[-1]
            pairs = halves(np.tril((back == 0) * near[rows, h] + (back == 1) * far[rows, h]) * dot(out.T, B.T), 20)
            high, low = (
                dot(p, X) + k[rows, h, None] * X + ((own == last) * dot(s, out) + (own == last + 1) * dot(t, out)).T
                for p, k, s, t in zip(pairs, skip, halves(now, 20), halves(later, 20))
            )
            y[rows, h] = nearest(high + (low >> 20), C["Y_CUT"] + finer - 20)
            kept = (own == end) * far[rows, h]
            now = (last == end) * now + (last + 1 == end) * later + dot(((own == end) * near[rows, h] + (own == end - 1) * far[rows, h]) * X.T, B)
            later, last = (last == end) * later + dot(kept * X.T, B), end

    y, end, bits = forked(scan, range(heads), x.shape), C[end], C["HEAD_ROOT"]["cut"]

    def gate(y, z, gain):
        g = y * silu(p["gate_scale"] * z, of_z).reshape(y.shape)
        length = nearest(((root(squares(g, 28)) >> bits) + 1) * gain, end["length_cut"])
        d = root((length**2).reshape(-1, groups, each).sum(-1) + p["norm_eps"]) + 1
        factor = ((end["root"] << C["INVERSE"] - 8) // d).repeat(each, 1)
        m = small(factor * gain >> C["INVERSE"] + end["length_cut"] + bits - end["bits"] - end["cut"]) + end["plus"]
        return nearest(g * m[..., None], end["cut"]).reshape(len(g), -1)

    return linear(by_rows(gate, y, linear(F, W["z"]), gain), W["wide_out" if p["precision"] == "high" else "out"])


def exp(gap):
    low = C["FALL_STEP"] - C["FALL_READ"]
    return np.take(FALLS, gap + 2**low - 1 >> low, mode="clip")


def blockwise(p, scores, top, v, first):
    own, step = first // p["chunk"] * p["chunk"], 2 ** C["FALL_STEP"]
    edges = [*range(0, own, p["block"]), own]
    lowered = np.maximum(-((np.maximum.reduceat(scores, edges, 1) - top) // step) - 1, 0)
    G = np.take([*C["segment_weights"], 0], lowered, mode="clip")
    P = np.split(exp(top - step * lowered.repeat(np.diff([*edges, len(v)]), 1) - scores), edges[1:], 1)
    more, coarser = p["rescale_bits"] + p["guard_bits"], p["guard_bits"] * (not own)
    total = (G * np.stack([x.sum(1) for x in P], 1)).sum(1, keepdims=True)
    a, b = halves(small(2 ** (C["AVERAGE"] + more) // big(total << coarser) << coarser) * G, 24)
    y, z = halves(np.stack([dot(x, u) for x, u in zip(P, np.split(v, edges[1:]))], 2), 24)
    high, middle, low = ((y * a[:, None]).sum(2), (y * b[:, None] + z * a[:, None]).sum(2), (z * b[:, None]).sum(2))
    return nearest(high + (middle + (low >> 24) >> 24), C["MIXED"]["cut"] + more - 48)


def softmax(p, q, k, v, first):
    """One head's rows from 'first' on, which lie in one chunk."""
    scores = np.where(first + np.arange(len(q))[:, None] >= np.arange(len(k)), dot(q, k.T), -(2 ** C["GAP"]))
    top = scores.max(1, keepdims=True)
    if p != "exp":
        return blockwise(p, scores, top, v, first)
    P = exp(top - scores)
    return nearest(2 ** C["AVERAGE"] // P.sum(1, keepdims=True) * dot(P, v), C["MIXED"]["cut"])


def attention(p, x, F):
    n, rows = len(x), ROWS if p["softmax"] == "exp" else min(ROWS, p["softmax"]["chunk"])
    q, k, v = (
        by_rows(partial(clamp, **C[name]), linear(y, p["W"][key])).reshape(n, -1, p["head_dim"])
        for y, key, name in ((F, "q", "QUERY"), (x, "k", "KEY"), (x, "v", "VALUE"))
    )

    def some(o, at):
        i, h = at
        o[i : i + rows, h] = softmax(p["softmax"], q[i : i + rows, h], *(a[: i + rows, h % p["kv_heads"]] for a in (k, v)), i)

    return linear(forked(some, [*product(range(0, n, rows), range(p["heads"]))], q.shape).reshape(n, -1), p["W"]["o"])


def unpacked(total):
    """PackedLinear's four outputs from five rows, clamped."""
    *z, spare = np.split(total, 5, 1)
    return clamp(np.concatenate([4 * z[i] + (z[i - 1] if i else 0) + C["BRAID"][i] * spare for i in range(4)], 1), **C["GATHERED"])


def moe(p, x, F):
    W, routed, shared = p["W"], p["expert"], p["shared"]
    code, step = by_rows(partial(cut, epsilon=0, box=C["LATENT_BOX"], **C["LATENT"]), linear(x, W["latent"]))
    row = by_rows(lambda x: features(x, **C["codes"]["up" if routed["up"]["bytes"] == 2 else "finer_up"]).astype(np.float32), code)
    score = by_rows(partial(curve, grid=C["CURVE_GRID"], **C["SIGMOID"], **C["curves"]["sigmoid"]), p["router_scale"] * linear(x, W["router"]))
    chosen = by_rows(lambda x: np.argsort(-x, 1, kind="stable")[:, : p["top_k"]], score + (W["bonus"].whole() << C["BONUS"]))
    own = np.take_along_axis(score, chosen, 1)
    share = nearest(own * p["gain"][chosen] * ((step * step << C["RATIO"]) // own.sum(1, keepdims=True)), C["SHARE"]["cut"])
    total = np.zeros((len(x), 5 * p["latent"] // 4), np.int64)

    def expert(e):
        rows, picks = np.nonzero(chosen == e)
        h = relu2(linear(row[rows], routed["W"]["up"], e, map), **C["ROUTED"]) * routed["W"]["grade"].rows([e])
        return rows, share[rows, picks, None] * linear(h, routed["W"]["down"], e, map)

    for rows, sums in pool.map(expert, np.unique(chosen)):
        total[rows] += sums
    h = by_rows(partial(relu2, **C["SHARED"]), linear(F, shared["W"]["up"]))
    return linear(by_rows(unpacked, total), W["routed_out"]) + shared["out_scale"] * linear(h, shared["W"]["down"])


def head(p, F, unused):
    return lambda rows: p["scale"] * linear(F[rows], p["W"]["lines"]) - (unused << 31) >> p["shift"]


def run(m, tokens):
    after, given = C["AFTER_NARROW"], m["embedding"]["W"]["lines"].rows([*tokens])
    x, step, F = rms_norm(m["embedding"]["norm"]["eps"], after, lambda x: x << C["START"] - C["EMBEDDING"], given)
    taps, capped = [x], step[:, 0] >> after["cap"] > 0
    for layer in m["layers"]:
        for p in layer:
            update = dict(Mamba2=mamba2, Attention=attention, MoE=moe)[p["is"]](p, x, F)
            after = C["AFTER_EXPERTS" if p["is"] == "MoE" else "AFTER_WIDE" if p.get("precision") == "high" else "AFTER_NARROW"]
            x, step, F = rms_norm(int(sum(p["norm"]["eps"])) << after["point"], after, lambda a, b, c: p["residual_scale"] * a * b + c, step, x, update)
            capped = capped | (step[:, 0] >> after["cap"] > 0)
        taps.append(x)
    return Run(taps + [x] * (m["depth"] - len(m["layers"])), head(m["head"], F, m["unused"]), capped)
