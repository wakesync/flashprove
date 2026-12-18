# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's calls in Python (CALLS.md), for the CPU prover.

Short numbers are float64 arrays here, and long ones arrays of integers in a stated unit. Codes stay in this process,
and their raw buffers hold only their number.
"""

from functools import cache
from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ends.layout import tiles
from functions.exact.format import *
from plan.tensors import Axis, Table

RAW_BF16 = True  # Such buffers come as their 16-bit words.
KEPT = []


def each(f, *arrays, results=1):
    return np.frompyfunc(f, len(arrays), results)(*arrays)


def floats(buffer, *shape):
    """The numbers of a bf16 buffer, with these last axes."""
    x = (buffer.astype(np.uint32) << 16).view(np.float32) if buffer.dtype == np.uint16 else buffer
    return x.astype(float).reshape(-1, *shape)


def fill(buffer, x):
    if buffer.dtype == np.uint16:
        x = x.astype(np.float32).view(np.uint32) >> 16
    buffer[:] = np.reshape(x, buffer.shape)


def whole(x, grid=GRID):
    return each(int, np.ldexp(x, -grid))


def slices(x):
    """Arrays that add up to x. The entries of each lie within 19 bits."""
    while x.any():
        unit = np.frexp(abs(x).max())[1] - 19
        yield (high := np.ldexp(np.trunc(np.ldexp(x, -unit)), unit))
        x = x - high


def product(a, b, grid):
    """The matrix product, exactly."""
    return sum((whole(x @ y, grid) for y in slices(b) for x in slices(a)), whole(0 * a @ b))


def normed(bufs):
    """x gain, and r as a column in units of 2^NORM_GRID."""
    gain, factor = floats(bufs["gain"]), bufs["factor"].astype(object).reshape(-1, 1)
    return floats(bufs["in"], len(gain)) * gain, (factor & 65535) << (factor >> 16)


def normed_product(bufs, role):
    """In units of 2^NORMED_GRID."""
    x, r = normed(bufs)
    return r * product(x, floats(bufs[role], x.shape[1]).T, 3 * GRID)


def routed_product(x, weights, choice, grid):
    out = np.zeros((len(x), weights.shape[2]), object)
    for expert in np.unique(choice):
        out[choice.ravel() == expert] = product(x[choice.ravel() == expert], weights[expert], grid)
    return out


# Codes and row words


class Codes(SimpleNamespace):
    """key, n, distance, k, D and phi, each on (card, entry)."""

    def by_cell(self, f):
        return each(cache(f), self.key, self.n)

    def part(self, name):
        """Integers, and how many of their bits lie behind the point."""
        e = entry(self.site)
        factors = {"B": "B1 B2", "E": "E1 E2", "mantissa": "size rate", "value": "mantissa E"}
        factors |= {"F": "F1 F2", "mantissa": "size size", "value": "mantissa F"} if hasattr(e.cell, "F1") else {}
        if name in factors:
            (a, i), (b, j) = map(self.part, factors[name].split())
            return a * b, i + j
        match name:
            case "psi":
                return self.phi - power(-1), POINT
            case "distance":
                return self.distance, POINT
            case "sum":
                return self.distance + self.by_cell(e.boundary), POINT
            case "D":
                return self.D, 0
            case "B1":
                return 1 << self.k // 8 * 32, -e.first
            case "B2":
                return 1 << self.k % 8 * 4, 0
            case "E1" | "E2" | "F1" | "F2":
                return each(getattr(e.cell, name).__getitem__, self.key), POINT * (name[1] == "1")
        return self.by_cell(lambda key, n: e.cell.numbers(key, n).get(name, 1)), 0

    def values(self):
        return (self.part("value")[0] / power(0)).astype(float)

    def keep(self, bufs, prefix):
        for role in bufs.keys() & {prefix, prefix + "cells", prefix + "distances"}:
            bufs[role][:, :4] = list(len(KEPT).to_bytes(4))
        KEPT.append(self)
        return self


def get(bufs, prefix=""):
    return KEPT[
        int.from_bytes(bufs[min(bufs.keys() & {prefix, prefix + "cells", prefix + "distances"})][0, :4].tobytes())
    ]


def put(bufs, prefix, site, S, grid=None, *masked):
    """S counts 2^grid, or the site's grid. Fills the codes and the values, as far as the call has their roles."""
    e, cards = entry(site), max(map(len, bufs.values()))
    S, masked = S.reshape(cards, -1) << POINT + (e.grid if grid is None else grid), [
        m.reshape(cards, -1) for m in masked
    ]
    key, n = [0 * S] * 2 if site.endswith("sums") else each(e.code, S, *masked, results=2)
    c = Codes(site=site, key=key, n=n)
    c.distance = S - c.by_cell(e.boundary)
    c.k, c.D, c.phi = each(e.measure, c.distance, results=3)
    if prefix + "out" in bufs:
        fill(bufs[prefix + "out"], c.values())
    return c.keep(bufs, prefix)


def put_words(buffer, fields, **numbers):
    """fields has each number's count of words."""
    rows = [
        b"".join(int(x).to_bytes(4 * n, "little") for x, n in zip(row, fields.values()))
        + bytes(-4 * sum(fields.values()) % 16)
        for row in zip(*(np.ravel(numbers[name]) for name in fields), strict=True)
    ]
    fill(buffer, np.frombuffer(b"".join(rows), np.uint32))


# The pass


def exact_norm(args, bufs, c):
    factor(bufs, (whole(floats(bufs["in"], c["width"])) ** 2).sum(1))


def factor(bufs, squares):
    width, epsilon = whole(floats(bufs["numbers"], 4), 2 * GRID).sum(1)
    total, width = squares + epsilon, width << -2 * NORM_GRID
    root = each(isqrt, width // total)
    e = each(int.bit_length, root) - NORM_BITS
    m = root >> e
    low, high = (m << e) ** 2, (m + 1 << e) ** 2
    fill(bufs["factor"], m + 65536 * e)
    put_words(
        bufs["words"],
        WORDS["norm"],
        mantissa=m - 2 ** (NORM_BITS - 1),
        spare=2**NORM_BITS - 1 - m,
        step=1 << e,
        costep=1 << 223 - e,
        factor=m << e,
        low=low,
        high=high,
        total=total,
        under=width - low * total,
        over=high * total - width - 1,
    )


def exact_qkv(args, bufs, c):
    for name, prefix, site in ("q", "q_sums", "sums"), ("k", "k_sums", "sums"), ("v", "v_", "value"):
        put(bufs, prefix, site, normed_product(bufs, name), NORMED_GRID)


def by_row(bufs, role, c):
    """A list on spans, on (slot, row)."""
    spans = bufs.get(role, np.zeros(c["cards"] * c["slots"] * c["positions"] // 32))
    return spans.astype(np.int64).repeat(32).reshape(-1, c["positions"])


def exact_turn(args, bufs, c):
    positions = (np.arange(c["positions"]) - 32 * by_row(bufs, "layout", c)).ravel()
    cos, sin = np.moveaxis(whole(floats(bufs["turn"], 1, HEAD // 2, 2, 2)).sum(-1)[positions], -1, 0)
    a, b = np.moveaxis(
        get(bufs, "sums").distance.reshape(len(positions), -1, HEAD // 2, 2) >> POINT + NORMED_GRID, -1, 0
    )
    put(bufs, "", "turned", np.stack([a * cos - b * sin, a * sin + b * cos], -1))


def exact_attend(args, bufs, c):
    rows, heads, (spans, keyspans), sources = (
        c["positions"],
        c["heads"],
        tiles(c),
        floats(bufs["sources"], c["sources"]).argmax(1),
    )
    q = floats(bufs["q"], rows, heads, HEAD).swapaxes(1, 2)
    k, v = (floats(bufs[name], rows, c["sources"], HEAD).swapaxes(1, 2)[:, sources] for name in "kv")
    row, bufs["picks"][...] = np.arange(rows), sources
    foreign = (
        by_row(bufs, "last", c)[:, None] < row[:, None] // 32
        if "last" in bufs
        else row // 32 < by_row(bufs, "layout", c)[..., None]
    )
    scores, step = product(q, k.swapaxes(2, 3), 2 * GRID), 8 << -2 * GRID - SCORE_UNIT
    awake = (floats(bufs["awake"])[:heads] if "awake" in bufs else np.ones(heads)).astype(int).reshape(heads, 1, 1)
    masked = np.broadcast_to((foreign | (row > row[:, None]))[:, None] | (awake == 0), scores.shape)
    reference = -(np.where(masked, scores.min(-1, keepdims=True), scores).max(-1, keepdims=True) // -step)
    S = np.where(masked, 0, reference * step) - scores

    tile, pos, head, key = np.ix_(*map(range, (len(spans), 32, heads, 32)))
    tiled, P = (slice(None), head, 32 * spans[tile] + pos, 32 * keyspans[tile] + key), np.zeros(S.shape)
    P[tiled] = put(bufs, "score_", "score", S[tiled], None, masked[tiled]).values().reshape(P[tiled].shape)
    total, one = whole(P, WEIGHT_GRID).sum(-1, keepdims=True) + (1 - awake), 1 << -MEAN_GRID - WEIGHT_GRID
    words = dict(
        factor=one // total,
        under=one % total,
        over=total - one % total - 1,
        reference=reference + 2**REFERENCE,
        others=((S < step) & ~masked).sum(-1, keepdims=True) - 1,
    )
    put_words(bufs["words"], WORDS["query"], **{name: (x * awake).swapaxes(1, 2) for name, x in words.items()})
    put(bufs, "", "mixed", (one // total * product(P, v, WEIGHT_GRID + GRID)).swapaxes(1, 2))


def exact_add(args, bufs, c):
    width, n = c["width"], bufs["weights"].size // c["width"]
    S = whole(floats(bufs["stream"], width), 2 * GRID) + product(
        floats(bufs["in"], n), floats(bufs["weights"], n).T, 2 * GRID
    )
    if "choice" in bufs:
        S += routed_product(
            floats(bufs["routed_in"], n), floats(bufs["routed_weights"], n, width), bufs["choice"], 2 * GRID
        )
    put(bufs, "", "long_stream" if "choice" in bufs else "stream", S)


def exact_route(args, bufs, c):
    logits, lift, (starts, shares) = (
        normed_product(bufs, "router"),
        1 << LIFT - NORMED_GRID,
        np.array(sigmoid_steps(), object).T,
    )
    best, choice, starts = logits.max(1), logits.argmax(1), np.append(starts << GRID - NORMED_GRID, 2 * lift)
    t = best + (whole(floats(bufs["dense"]))[0] * lift >> -GRID)
    step = np.searchsorted(starts, t, "right") - 1
    gaps, first = np.hstack(
        [best[:, None] - logits, np.zeros((len(best), -c["experts"] % 128), object)]
    ), 1 << choice.astype(object)
    ties = (gaps == 0) @ (1 << np.arange(gaps.shape[1], dtype=object)) // (2 * first)
    put(bufs, "gap_", "margin", gaps)
    put_words(
        bufs["words"],
        WORDS["route"],
        best=best + lift,
        under=t - starts[step],
        over=starts[step + 1] - t - 1,
        share=shares[step] * normed(bufs)[1].ravel(),
        step=1 << step.astype(object),
        sigmoid=shares[step],
        first=first,
        ties=ties,
    )
    fill(bufs["choice"], choice)
    fill(bufs["share"], each(code_of, shares[step]))


def exact_neurons(args, bufs, c):
    def sums(part, name):
        if not part:
            return normed_product(bufs, name)
        (x, r), share = normed(bufs), each(value_of, bufs["share"].reshape(-1, 1))
        return (
            r * share * routed_product(x, floats(bufs[part + name], c["width"], c["neurons"]), bufs["choice"], 3 * GRID)
        )

    for part in ["", "routed_"][: 1 + ("choice" in bufs)]:
        gates, ups = put(bufs, part + "gate_", part + "gate", sums(part, "gate")), sums(part, "up")
        put(bufs, part + "up_sums", "sums", ups, entry(part + "gate").grid)
        put(bufs, part, part + "neuron", whole(gates.values(), SILU_GRID).reshape(ups.shape) * ups)


# The proof

LAID = {}  # a table's committed bits -> its planes and codes


def exact_lay(args, bufs, c):
    fields, values = {}, {}
    for i, site in enumerate(args["sites"]):
        e, codes = entry(site), get(bufs, str(i))
        planes = each(e.planes, codes.key, codes.n, codes.k, codes.D).ravel()
        for name, n in e.fields.items():
            for first in range(0, n, 60):
                fields[f"{name}{i}_{first}"] = min(n - first, 60)
                values[f"{name}{i}_{first}"] = np.array([p[name] >> first & 2**60 - 1 for p in planes], np.int64)
        if site.endswith("/second"):
            values[f"short{i}_0"] = codes.short.astype(np.int64).ravel()
    t = Table("", Axis("card", c["cards"], True, kept=True), (), Axis("slot", args["slots"]), Axis("lane", 32), fields)
    planes = t.pack({name: values[name] for name in fields})
    if "table" in bufs:
        fill(bufs["table"], planes)
    if "bits" in bufs:
        places = planes.reshape(codes.key.size // (32 * args["slots"]), -1)
        fill(
            bufs["bits"], np.stack([np.bitwise_xor.reduce(places[:, rows], 1) for rows in args["parities"]["rows"]], 1)
        )
        LAID[bufs["bits"].tobytes()] = planes, codes


def exact_restore(args, bufs, c):
    planes, codes = (None, get(bufs, "0distances")) if "0distances" in bufs else LAID[bufs["bits"].tobytes()]
    fill(bufs["table"], planes) if "table" in bufs else codes.keep(bufs, "0")


def exact_squares(args, bufs, c):
    words, first = args["words"], 0
    totals = np.zeros((bufs["table"].shape[1] // words, c["cards"]), object)
    for i, site in enumerate(args["sites"]):
        phi, (row, column) = get(bufs, str(i)).phi.T, divmod(np.arange(site["entries"]), site["row"])
        np.add.at(totals, first + (row // 32 * site["row"] + column) // 128, phi * (power(0) - phi))
        first -= site["entries"] // -BLOCK
    put_words(bufs["table"], {"total": words}, total=totals.T >> 2 * POINT - 32 * (words - 1))


def exact_draw(args, bufs, c):
    drawn = (bufs["places"][..., None].astype(np.int64) * args["run"] + np.arange(args["run"])).reshape(
        len(bufs["places"]), -1
    )
    codes = Codes(
        **{name: x if name == "site" else np.take_along_axis(x, drawn, 1) for name, x in vars(get(bufs, "in_")).items()}
    ).keep(bufs, "")
    if "second_distances" in bufs:
        short = each(lambda D: entry("margin").planes(0, 0, 0, D)["short"], codes.D)
        put(bufs, "second_", args["site"] + "/second", codes.phi, -POINT).short = short


def residues(bufs, prefix, part):
    q, (x, point) = bufs["prime"][0, -1], get(bufs, prefix).part(part)
    return x % q * pow(2, -point, q) % q


def exact_part(args, bufs, c):
    fill(bufs["out"], residues(bufs, "", args["part"]))


def exact_words(args, bufs, c):
    words = bufs["table"].reshape(-1, args["words"])[:, args["first"] :][:, : args["count"]]
    fill(
        bufs["out"], np.array([int.from_bytes(row.tobytes(), "little") for row in words], object) % bufs["prime"][0, -1]
    )


def exact_fold(args, bufs, c):
    for role in (role.removesuffix("_fold") for role in bufs if role.endswith("_fold")):
        x = residues(bufs, role[0], role[1:]).reshape(c["cards"], args["J1"], args["A"], -1, 32)
        fill(
            bufs[role + "_fold"],
            (x * bufs[role + "_weights"].reshape(len(x), args["J1"], 1, -1, 1)).sum((1, 3)) % bufs["prime"][0, -1],
        )


def call(name, args, bufs, config):
    from functions.exact import (
        ends_model,
        model,
    )  # The prover runs a second copy of this file, and codes are kept in one.

    if hasattr(model, name):
        return getattr(model, name)(args, bufs, config)
    ends_model.call(name, args, bufs, config)
