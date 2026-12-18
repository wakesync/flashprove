# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of the total program in Python (CALLS.md, last section), where they differ from model.py's."""

import numpy as np

from functions.exact.model import fill, floats, get, product, put, put_words
from functions.far import model
from functions.far.format import *
from functions.far.model import LIMB, by_row, pack, picks, put_field, seen, split, unpack
from plan.program import PRIME

KEPT = DEAD + (STEP << CELL)
BY_CELL = np.array(
    [CURVE[y % 2**CELL] << OCTAVES + STEP - 1 - (y >> CELL) for y in range(KEPT)] + [0], object
)  # in units of 2^(WEIGHT_GRID - STEP)


def coded(words):
    """Sign, M and rank, all 0 for a zero."""
    sign, mantissa, exponent = split(words)
    mantissa = np.where(exponent, mantissa, mantissa - 128)
    up = np.where(exponent, 0, 8 - np.frexp(mantissa)[1])
    return sign, mantissa << up, np.where(mantissa, exponent.clip(1) + 7 - up, 0)


def near(product, shift):
    return np.where(shift >= 0, product << shift.clip(0, 40), (product >> (-shift - 1).clip(0, 40)) + 1 >> 1)


def rests(q, k):
    """From bf16 words on (head, token, coordinate) to s - 128 c and c_l - 16 c_(l + 1) for all l, with c_64 last, on (.., head, row, key)."""
    (sign, mantissa, rank), (other, factor, power) = ([x.reshape(a.shape) for x in coded(a)] for a in (q, k))
    out = np.zeros((RUNGS + 2, *q.shape[:2], k.shape[1]), np.int32)
    place = np.ogrid[tuple(map(slice, out.shape[1:]))]
    for i in range(HEAD):
        size, shift = mantissa[..., i, None] * factor[:, None, :, i], rank[..., i, None] + power[:, None, :, i] - WHOLE
        signs = 1 - 2 * (sign[..., i, None] ^ other[:, None, :, i])
        out[0] += signs * np.where(shift < 0, near(size, shift + 7) - WIDE_CELL * near(size, shift), 0)
        for rung in ((shift // 4 + step).clip(-1) for step in range(6)):
            own = shift - 4 * rung
            rest = (
                np.where(rung < RUNGS, near(size, own) - 16 * near(size, own - 4), near(size, own))
                * (rung >= 0)
                * (rung <= RUNGS)
            )
            out[(rung.clip(0, RUNGS) + 1, *place)] += signs * rest
        out[-1] += signs * near(size, shift - 4 * RUNGS) * (shift // 4 > RUNGS)
    return out


def long(words):
    return sum(words[..., i].astype(object) << 32 * i for i in range(words.shape[-1]))


def far_attend(args, bufs, c):
    def weights(top):
        """With those that a reference of one less revives."""
        y = np.where(sees, (top * (STEP << FINE) - s) // WIDE_CELL, KEPT).clip(0, KEPT).astype(int)
        return (BY_CELL[y] >> STEP) * (y < DEAD), BY_CELL[y] * (y >= DEAD)

    q, (source, live) = bufs["q"].reshape(-1, c["heads"], HEAD).swapaxes(0, 1), picks(bufs, c)
    rest, *steps = rests(q, bufs["k"].reshape(-1, c["sources"], HEAD).swapaxes(0, 1)[source])
    s = rest.astype(object) + WIDE_CELL * sum(x.astype(object) << 4 * i for i, x in enumerate(steps) if x.any())
    sees, live, one = seen(c, floats(bufs["far"])[0]), live[:, None, None], 1 << -WEIGHT_GRID
    top = -(np.where(sees, s, -(2**300)).max(-1, keepdims=True) // -(STEP << FINE))
    while (heavy := weights(top)[0].sum(-1, keepdims=True) > one).any():
        top += heavy
    P, revived = (x * live for x in weights(top))
    revived = revived.sum(-1, keepdims=True)
    total = P.sum(-1, keepdims=True) + ~live * np.array(one, object)
    factor = (one << -MEAN_GRID) // total
    under, fields = (one << -MEAN_GRID) - factor * total, WORDS["total"]
    words = dict(
        factor=factor,
        above=factor - 2**-MEAN_GRID,
        under=under,
        over=total - under - 1,
        margin=(total << STEP) + revived - one - 1,
    )
    put_words(bufs["words"], fields, **{name: words[name].swapaxes(0, 1) for name in fields})
    v = floats(bufs["v"], c["sources"], HEAD).swapaxes(0, 1)[source]
    put(
        bufs,
        "",
        "far_mixed",
        (words["factor"] * product(np.ldexp(P.astype(float), WEIGHT_GRID), v, WEIGHT_GRID + GRID)).swapaxes(0, 1),
    )
    bufs["picks"][...] = np.where(picks(bufs, c)[1], source, NO_SOURCE)
    tops = (top * live).swapaxes(0, 1) + 2 ** (TOP_BITS - 1)
    fill(bufs["tops"], np.concatenate([tops >> 32 * i & 2**32 - 1 for i in range(9)], -1))


def far_reach(args, bufs, c):
    top = long(bufs["tops"].reshape(-1, c["heads"], 9))
    fill(bufs["rows"], pack({"top": by_row(top)}, {"top": TOP_BITS}, args["abreast"]["rows"], c["cards"]))
    on = np.tile(floats(bufs["sources"]).astype(int).repeat(32), c["cards"])
    fill(
        bufs["copies"],
        pack({"on": on, "far": 0 * on + int(floats(bufs["far"])[0])}, {"on": 1, "far": 1}, c["sources"], c["cards"]),
    )


def far_codes(args, bufs, c):
    (sign, mantissa, rank), exponent = coded(bufs["in"]), split(bufs["in"])[2]
    level = (exponent - 1).clip(0) // 4 - np.unpackbits(bufs["carries"], -1, bitorder="little").reshape(-1, HEAD)
    power = rank - 4 * level
    fill(
        bufs["bits"],
        pack(
            {"all": mantissa % 128 | sign << 7 | power << 8 | rank // 4 << 12},
            {"all": TOTAL_BITS},
            args["abreast"],
            c["cards"],
        ),
    )
    fill(bufs["mantissa"], mantissa * (1 - 2 * sign))
    fill(bufs["power"], 1 << power >> 1)


def looks(x):
    return x % 256 | 4 * (x >> 12) + (x >> 8) % 4 << 8


def far_lay(args, bufs, c):
    x = unpack(bufs["bits"], TOTAL_BITS, args["abreast"])
    power = x >> 8 & 15
    fields = dict(
        high=(power > 0) << (x >> 4 & 15),
        low=1 << x % 16 >> 1,
        both=x % 16 * (x >> 7 & 1),
        power=1 << power >> 1,
        rank=1 << (x >> 12).astype(object) >> 1,
    )
    fill(bufs["table"], pack(fields, TOTAL_CODE, args["abreast"], c["cards"]))
    fill(bufs["looks"], looks(x).astype(np.uint32).view(np.uint8))


def sums(bufs, c):
    """The integers total, mix and revived."""
    words = bufs["words"].reshape(len(bufs["words"]), -1, 24)
    factor, under, margin = long(words[..., :2]), long(words[..., 4:10]), long(words[..., 16:22])
    total = ((1 << -MEAN_GRID - WEIGHT_GRID) - under) // factor
    S = get(bufs, "distances").part("sum")[0] >> POINT + MEAN_GRID + WEIGHT_GRID + GRID
    return (
        total * np.resize(bufs["picks"] < NO_SOURCE, factor.shape),
        S.reshape(*factor.shape, HEAD) // factor[..., None],
        margin + (1 << -WEIGHT_GRID) + 1 - (total << STEP),
    )


def far_heads(args, bufs, c):
    def values(side):
        x = looks(unpack(bufs[side + "_bits"], TOTAL_BITS, args["abreast"][side]))
        x = (
            np.ldexp((1 - 2 * (x >> 7 & 1)) * (128.0 + x % 128) * (x >= 256), (x >> 8) - 141)
            .astype(np.float32)
            .view(np.uint32)
            >> 16
        )
        return x.astype(np.uint16).reshape(-1, x.size // tokens // HEAD, HEAD).swapaxes(0, 1)

    tokens = c["cards"] * c["slots"] * c["positions"]
    rows = (
        unpack(bufs["rows"], TOP_BITS, args["abreast"]["rows"])
        .reshape(-1, c["heads"], 32)
        .swapaxes(0, 1)
        .reshape(c["heads"], -1)
    )
    model.by_head(bufs, c, values("q"), values("k"), np.stack([rows >> 32 * i & 2**32 - 1 for i in range(9)], -1))


def distances(q, k, tops, c):
    """Each push's d."""
    rest, *steps = rests(q, k)
    top = long(tops.reshape(*q.shape[:2], 9))[..., None] << 11
    digits = [(top >> 4 * i & 15).astype(np.int32) for i in range(RUNGS)] + [
        ((top >> 4 * RUNGS) - 2**12).astype(np.int32)
    ]
    middles, tops = [c["mid"] // WIDE_CELL, *(x for x, _ in STEPS)], [*(16 * x for _, x in STEPS), 0]
    first, *rungs = (digit - step + middle + most for digit, step, middle, most in zip(digits, steps, middles, tops))
    return [first, rest + c["mid"], *rungs]


def labels(first, second, *rungs):
    out = [rungs[-1]]
    for d, (middle, top) in zip(reversed([first, *rungs[:-1]]), reversed(STEPS)):
        out.append(d - 16 * (top - (out[-1] - middle).clip(BOTTOM, top)))
    return [out.pop() - (second + WIDE_CELL - 1) // WIDE_CELL, second, *reversed(out)]


# The link


def entries(bufs):
    """Sign (0 for a zero), rank and M - 128, on (card, entry)."""
    x = bufs["looks"].view(np.uint32).astype(np.int64)
    return (1 - 2 * (x >> 7 & 1)) * (x >= 256), x >> 8, x % 128


def histogram(bufs, c, sources, ranks, *weights):
    """weights are pairs: a shift of the rank, and an array on (strip, position in it, head). The result has a first axis of limbs."""
    sign, rank, mantissa = (x.reshape(-1, weights[0][1].shape[1], len(sources), HEAD) for x in entries(bufs))
    shape, (strip, _, head, coordinate) = (len(rank), c["sources"], HEAD, ranks, 128), np.ogrid[
        tuple(map(slice, rank.shape))
    ]
    places, values = [], []
    for shift, w in weights:
        limbs = np.stack([(w % PRIME >> LIMB * i & 2**LIMB - 1).astype(np.float32) for i in range(11)])[..., None]
        places.append(
            np.ravel_multi_index(
                np.broadcast_arrays(strip, sources[head], coordinate, (rank - shift).clip(0), mantissa), shape
            )[counts := rank >= shift]
        )
        values.append((limbs * sign)[:, counts])
    out = np.empty((11, *shape))
    for limb, x in zip(out, np.concatenate(values, 1)):
        limb.flat = np.bincount(np.concatenate(places), x, limb.size)
    return out


def far_rows(args, bufs, c):
    live = bufs["picks"].ravel() < NO_SOURCE
    on_row = bufs["on_strip"].reshape(-1, 1, 1) * bufs["on_head"].ravel() * live
    weights = [(-7, bufs["fine"].ravel()), *((4 * i, x) for i, x in enumerate(bufs["coarse"].reshape(RUNGS + 1, -1)))]
    put_field(
        bufs["out"],
        histogram(
            bufs,
            c,
            bufs["picks"].ravel() * live,
            4 * UPPER["q"],
            *((shift, on_row * x[:, None]) for shift, x in weights),
        ),
    )


def far_keys(args, bufs, c):
    sources, on_key, ranks = np.arange(c["sources"]), bufs["on_key"].reshape(1, -1, 1), 4 * UPPER["k"]
    put_field(bufs["K"], histogram(bufs, c, sources, ranks, (0, on_key)))
    W = histogram(bufs, c, sources, ranks, (0, on_key * bufs["on_strip"].reshape(-1, 1, 1)))
    for limb in W:
        limb[:] = (model.strips_seen(bufs, c, len(limb)) @ limb.reshape(len(limb), -1)).reshape(limb.shape)
    W = W.reshape(len(W), -1, ranks, 128)
    out, sizes = np.zeros((*W.shape[:2], 4 * UPPER["q"], 128)), np.arange(128, 256)
    column, rank = np.nonzero(W.any((0, 3)))
    for shift in range(-16, 0):
        own = (WHOLE + shift - rank >= 0) & (WHOLE + shift - rank < out.shape[2])
        out[:, column[own], WHOLE + shift - rank[own]] += W[:, column[own], rank[own]] @ near(
            np.outer(sizes, sizes), np.array(shift)
        ).astype(float)
    values = sum((W[i] @ sizes).astype(np.int64).astype(object) << LIMB * i for i in range(len(W))) * 2 ** np.arange(
        ranks, dtype=object
    )
    later = np.cumsum(values[:, ::-1], 1)[:, ::-1]  # over all ranks from this one on
    for a in range(WHOLE - ranks + 1, out.shape[2]):
        whole = later[:, WHOLE - a] * pow(2, a - WHOLE, PRIME) % PRIME
        out[:, :, a] += (
            np.stack([(whole >> LIMB * i & 2**LIMB - 1).astype(float) for i in range(11)])[..., None] * sizes
        )
    put_field(bufs["out"], out)


def far_look(args, bufs, c):
    (sign, rank, mantissa), part, w = entries(bufs), args["part"], {role: x.ravel() for role, x in bufs.items()}
    position = np.arange(rank.shape[1]) // (HEAD * c["heads" if args["side"] == "q" else "sources"])
    if part in ("high", "low", "mantissa"):
        out = (sign * w["high"][mantissa // 16] if "high" in w else 1) * (w["low"][mantissa % 16] if "low" in w else 1)
    elif part == "above":
        out = w["above"][rank // 4]
    elif part == "below":
        out = w["below"][rank % 4]
    elif part == "stepped":
        out = (steps := w["stepped"].reshape(-1, UPPER["k"]))[position % len(steps), rank // 4]
    elif args["side"] == "k":
        out = w["up"][rank // 4] * w["down"][rank % 4]
    else:
        on, position = np.outer(w["up"], w["down"]).ravel() % PRIME, position % w["fine"].size
        out = w["fine"][position] * on[rank + 7] + sum(
            x[position] * on[rank - 4 * i] * (rank >= 4 * i)
            for i, x in enumerate(w["coarse"].reshape(RUNGS + 1, -1))
            if 4 * i <= rank.max()
        )
    fill(bufs["out"], out)


def far_tally(args, bufs, c):
    rank = entries(bufs)[1].reshape(c["cards"], -1, bufs["on_chunk"].shape[1], 32) // 4
    out, (card, token, *_) = np.zeros((*rank.shape[:2], UPPER["k"]), object), np.ogrid[tuple(map(slice, rank.shape))]
    np.add.at(out, (card, token, rank), bufs["on_chunk"][:, None, :, None] * bufs["on_lane"].ravel())
    fill(bufs["out"], out)
