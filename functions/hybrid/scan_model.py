# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of scan.py in Python (CALLS.md)."""

from bisect import bisect

from functions.exact.gadgets import hot
from functions.exact.model import *
from functions.hybrid.scan_format import *

STARTS = [
    (base << e, piece, e)
    for piece, (base, own) in enumerate(zip(BASES, WIDTHS))
    for e in (range(2, POWERS) if own is None else [own])
]
STARTS.sort()


def by_lanes(x):
    """From (token, ...) to (span, ..., position)."""
    return np.moveaxis(x.reshape(-1, 32, *x.shape[1:]), 1, -1)


def by_tokens(buffer, c, *shape):
    """The reverse, on (slot, position, ...)."""
    return np.moveaxis(buffer.reshape(-1, *shape, 32), -1, 1).reshape(-1, c["positions"], *shape)


def lay_bits(bufs, name, values, c):
    t = Table(
        "",
        Axis("card", c["cards"], True, kept=True),
        (),
        Axis("slot", 1),
        Axis("lane", 32),
        own := fields(c["positions"])[name],
        align=1,
    )
    rows = t.pack({field: by_lanes(values[field]) for field in own})
    abreast = next(
        k
        for k in range(1, 385)
        if rows.size % (k * t.width) == 0 and rows.size // (k * t.width) * (k * t.width + 3 & -4) == bufs[name].size
    )
    fill(bufs[name], np.pad(rows.reshape(-1, abreast * t.width), ((0, 0), (0, -abreast * t.width % 4))))


def curve(c, name, piece, r, laid):
    def lay(i, a, cut):
        laid[f"{name}{i}"] = a
        return a >> cut

    return c.run(lambda values: np.array(values, object)[piece.astype(int)], lambda n: r >> c.places - n, lay)


def parts(c, a):
    return a >> LOG, (a >> c.places) % c.count, a % 2**c.places


def seen(bufs, c):
    """Each token's position in its text."""
    return np.arange(c["positions"]) - 32 * by_row(bufs, "layout", c)


def scan_in(args, bufs, c):
    for name in "x", "bc", "step":
        put(bufs, name + "_sums", "sums", normed_product(bufs, name), NORMED_GRID)
    put(bufs, "z_", "gate", normed_product(bufs, "z"))


def scan_steps(args, bufs, c):
    heads, point, s, d = c["scan_heads"], 23 - NORMED_GRID, {}, {}
    t = (
        (get(bufs, "sums").distance.reshape(-1, heads) >> POINT + NORMED_GRID)
        + whole(floats(bufs["bias"])[:heads], NORMED_GRID)
    ) * OCTAVES
    start, piece, e = each(lambda x: STARTS[max(bisect(STARTS, (x >> point, 99)) - 1, 0)], t, results=3)
    first, last = (1 * (piece == end).astype(object) for end in (0, STEP.count - 1))
    shift = point + e - STEP.places
    r = (1 - first - last) * (t - (start << point) >> shift)
    within = t - (start << point) - (r << shift)
    margins = [within + (first << FAR + point), (1 - first << shift) + (last << FAR + point) - within]
    put(bufs, "margin_", "scan_margin", np.hstack([*margins, np.zeros((len(t), -2 * heads % 128), object)]))
    log = curve(STEP, "log", piece, r, s) + (e << LOG)
    s |= {"piece": each(hot, piece), "power": each(hot, e), "r": r}

    octave, piece, r = parts(DECAY, log + whole(floats(bufs["rate"], 4)[:heads], -LOG).sum(1))
    held, lost = octave.clip(FAINT - 1, FULL), WINDOWS * BUCKET << DEPTH
    decay = np.where(held == FULL, lost, curve(DECAY, "decay", piece, r, d) * each(hot, held + 1 - FAINT)).reshape(
        -1, c["positions"], heads
    )
    d |= {
        "octave": each(hot, held + 1 - FAINT),
        "below": (held - octave).clip(0),
        "above": (octave - held).clip(0),
        "piece": each(hot, piece),
        "r": r,
    }
    depth, ages, rows = 0, np.zeros((WINDOWS, *decay[:, 0].shape), int), []
    for i, opening in enumerate(seen(bufs, c).T[..., None] == 0):
        total, before = np.where(opening, lost, depth + decay[:, i]), ages * ~opening
        jump, depth = (total // (BUCKET << DEPTH)).astype(int), total % (BUCKET << DEPTH)
        ages = np.array([sum((jump == j) * (before[k - j] + 1) for j in range(k + 1)) for k in range(WINDOWS)])
        rows.append([depth, jump, *before, *((jump <= k) * i - ages[k] for k in range(WINDOWS))])
    depth, jump, *counts = np.moveaxis(np.array(rows, object), 0, 2).reshape(-1, len(t), heads)
    octave, piece, r = parts(QUERY, depth >> DEPTH - LOG)
    u = curve(QUERY, "query", piece, r, d) << BUCKET - 1 - octave
    d |= {
        "low": depth % 2 ** (DEPTH - LOG),
        "depth": each(hot, octave),
        "depth_piece": each(hot, piece),
        "depth_r": r,
        "u": u,
        "jump": each(hot, jump),
    }
    d |= {f"age{k}": counts[k] for k in range(WINDOWS)}

    octave, piece, r = parts(UP, log + (depth >> DEPTH - LOG))
    s["key"], d["key_piece"], d["key_r"] = each(hot, octave - LEAST), each(hot, piece), r
    lists = {
        "key": curve(UP, "up", piece, r, d) + (octave - LEAST << 16),
        "down": curve(DOWN, "down", piece, r, d),
        "query": u + (jump << 24),
    }
    marks = dict(zip(("high", "low"), divmod(np.stack(counts[WINDOWS:], -1).astype(int), 32)))
    for name, x in (lists | {name: by_lanes(x) for name, x in marks.items()}).items():
        fill(bufs[name], x)
    lay_bits(bufs, "steps", s, c)
    lay_bits(bufs, "curves", d, c)
    lay_bits(bufs, "state", d, c)
    lay_bits(
        bufs, "marks", {name: x[..., None] == np.arange(max(c["positions"] // 32, 32)) for name, x in marks.items()}, c
    )


def scan_conv(args, bufs, c):
    taps, own = whole(floats(bufs["taps"][:1], TAPS)), seen(bufs, c)[..., None]
    sums = get(bufs, "sums").distance.reshape(*own.shape[:2], -1) >> POINT + NORMED_GRID
    S = sum(np.roll(sums, lag, 1) * (own >= lag) * taps[:, TAPS - 1 - lag] for lag in range(TAPS)) + whole(
        floats(bufs["bias"][:1]), CONV_GRID
    )
    values = whole(put(bufs, "gate_", "scan_gate", S).values(), SILU_GRID)
    if args["part"] == "x":
        return put(
            bufs, "", "scan_x", values.reshape(-1, CHANNELS) * (bufs["key"].reshape(-1, 1) % 65536).astype(object)
        )
    values = values.reshape(-1, STATES)
    floor = (each(lambda x: max(x, ~x).bit_length(), values).max(1, keepdims=True) + SILU_GRID - GRID - WHOLE).clip(0)
    codes = put(bufs, "", "scan_whole", values << FLOORS - 1 - floor)
    others = codes.part("highest")[0].reshape(values.shape).sum(1, keepdims=True) - (floor > 0)
    fill(bufs["out"], codes.part("size")[0])
    fill(bufs["floor"], floor)
    for table in "floors", "counts":
        lay_bits(
            bufs,
            table,
            {name: x.reshape(-1, 2 * c["groups"]) for name, x in (("floor", each(hot, floor)), ("others", others))},
            c,
        )


def windows(bufs, c):
    """On (slot, head, query, key)."""
    buckets = (bufs["query"].reshape(-1, c["positions"], c["scan_heads"]) >> 24).astype(int).cumsum(1).swapaxes(1, 2)
    since = buckets[..., None] - buckets[..., None, :]
    return np.tril(np.where(since < WINDOWS, 2.0 ** (-BUCKET * since.clip(0, WINDOWS)), 0))


def raised(bufs, c):
    """The units of B and of C over 2^GRID, on (slot, head, position)."""
    floor = bufs["floor"].reshape(-1, c["positions"], 2, c["groups"]).repeat(c["scan_heads"] // c["groups"], 3)
    return 1 << floor.astype(object).transpose(2, 0, 3, 1)


def pairs(bufs, c):
    """In units of 2^PAIR_GRID."""
    key = bufs["key"].reshape(-1, c["positions"], c["scan_heads"]).swapaxes(1, 2) >> 16
    return whole(windows(bufs, c), PAIR_GRID - LEAST) * (raised(bufs, c)[0] << key)[:, :, None]


def queries(bufs, c):
    return (bufs["query"].reshape(-1, c["positions"], c["scan_heads"]).swapaxes(1, 2) % 2**24).astype(
        object
    ) * raised(bufs, c)[1]


def scan_scan(args, bufs, c):
    heads, groups = c["scan_heads"], c["groups"]
    x = whole(floats(bufs["x"], c["positions"], heads, CHANNELS).swapaxes(1, 2))
    B, C = floats(bufs["bc"], c["positions"], 2, groups, STATES).transpose(2, 0, 3, 1, 4)
    sums = (pairs(bufs, c) * product(C, B.swapaxes(2, 3), 0).repeat(heads // groups, 1)) @ x
    skip = (
        whole(floats(bufs["skip"])[:heads]) * bufs["down"].reshape(-1, c["positions"], heads).astype(object)
        << DOWN_GRID + 2 * GRID - SCAN_GRID
    )
    y = (queries(bufs, c)[..., None] * sums).swapaxes(1, 2) + skip[..., None] * x.swapaxes(1, 2)
    put(bufs, "y_", "scan_sums", y)
    put(bufs, "", "scan_gated", whole(get(bufs, "z_").values(), SILU_GRID).reshape(y.shape) * y)


def scan_norm(args, bufs, c):
    exact_norm(args, bufs, c | {"width": c["scan_heads"] // c["groups"] * CHANNELS})


def scan_update(bufs, c):
    """In units of 2^NORMED_GRID."""
    (x, r), groups = normed({role: bufs["scan_" + role] for role in ("in", "gain", "factor")}), c["groups"]
    weights = floats(bufs["scan_weights"], groups, x.shape[1] // groups).transpose(1, 2, 0)
    return (
        r.reshape(-1, groups).T[..., None] * product(x.reshape(len(x), groups, -1).swapaxes(0, 1), weights, 3 * GRID)
    ).sum(0)


# The proof. Residues on heads lie as (slot, span, head, position).


def scan_divided(args, bufs, c):
    q, under = bufs["prime"][0, -1], by_lanes(queries(bufs, c).swapaxes(1, 2).reshape(-1, c["scan_heads"]))
    fill(
        bufs["out"],
        bufs["in"].reshape(under.shape) * each(lambda x: pow(x, -1, q), under) * 2 ** -(QUERY_GRID + GRID) % q,
    )


def scan_states(args, bufs, c):
    q, groups = bufs["prime"][0, -1], c["groups"]
    x = by_tokens(bufs["x"], c, c["scan_heads"]) * np.tile(bufs["weights"][0], groups) % q
    by_group = (pairs(bufs, c) * x.swapaxes(1, 2)[:, :, None]).reshape(len(x), groups, -1, *[c["positions"]] * 2).sum(
        2
    ) % q
    B = whole(floats(bufs["bc"], c["positions"], 2, groups, STATES)[:, :, 0].swapaxes(1, 2), 0)
    fill(bufs["out"], (by_group @ B).swapaxes(1, 2) * pow(2, PAIR_GRID + GRID, q) % q)


def scan_reach(args, bufs, c):
    q = bufs["prime"][0, -1]
    reach = bufs["weights"][0] @ whole(windows(bufs, c), PAIR_GRID - LEAST) * pow(2, PAIR_GRID - LEAST, q) % q
    fill(bufs["out"], by_lanes(reach.swapaxes(1, 2).reshape(-1, c["scan_heads"])))
