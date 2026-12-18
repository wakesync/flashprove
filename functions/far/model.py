# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's calls in Python (CALLS.md), for the CPU prover."""

import numpy as np

from functions.exact.model import fill, floats, get, product, put, put_words, whole
from functions.far import tokens_model
from functions.far.format import *
from functions.far.tokens import parts
from functions.far.tokens_model import positions
from plan.program import PRIME, round_up

RAW_BF16 = True
HALVED = {
    ("far_take", "states"),
    ("far_push", "factor"),
    ("far_push", "out"),
    ("far_push", "undo"),
    ("far_rows", "out"),
    ("far_keys", "out"),
    ("far_keys", "K"),
}
BY_CELL = np.array([CURVE[y % 2**CELL] << OCTAVES - 1 - (y >> CELL) for y in range(DEAD)] + [0], object)


def picks(bufs, c):
    """Each head's source, and whether it has one."""
    sources = floats(bufs["sources"], c["sources"])
    return sources.argmax(1), sources.any(1)


def by_request(x, c):
    """The largest of each request's tokens, for each token."""
    request, _ = positions(c)
    most = {i: x[request == i].max(0) for i in np.unique(request)}
    return np.array([most[i] for i in request])


# Scores and weights


def seen(c, far):
    """On (token, key)."""
    (request, position), chunk = positions(c), c["length"] if far else c["positions"]
    return (
        (position <= position[:, None])
        & (request == request[:, None])
        & (position // chunk == position[:, None] // chunk)
    )


def scores(q, k, bits):
    """The sums of rounded products, on (head, row, key), where they are under 2^62."""
    out = np.zeros((*q.shape[:2], k.shape[1]), np.int64)
    for c in range(HEAD):
        x = np.ldexp(q[..., c, None] * k[:, None, :, c], bits + SCORE_UNIT)
        out += np.copysign(np.floor(abs(x) + 0.5), x).clip(-(2**54), 2**54).astype(np.int64)
    return out


def far_attend(args, bufs, c):
    def weights(top):
        return BY_CELL[np.where(sees, (top * (STEP << FINE) - s) // WIDE_CELL, DEAD).clip(0, DEAD)]

    q, (source, live) = floats(bufs["q"], c["heads"], HEAD).swapaxes(0, 1), picks(bufs, c)
    k, v = (floats(bufs[name], c["sources"], HEAD).swapaxes(0, 1)[source] for name in "kv")
    s, sees, live = scores(q, k, FINE), seen(c, floats(bufs["far"])[0]), live[:, None, None]
    top = -(np.where(sees, s, -(2**62)).max(-1, keepdims=True) // -(STEP << FINE))
    while (heavy := weights(top).sum(-1, keepdims=True) > 1 << -WEIGHT_GRID).any():
        top += heavy
    P, one = weights(top) * live, 1 << -MEAN_GRID - WEIGHT_GRID
    total = P.sum(-1, keepdims=True) + ~live * np.array(1 << -WEIGHT_GRID, object)
    assert (one // total < 2**32).all(), "only dead keys raise a row's reference"
    words, fields = (
        dict(
            factor=(factor := one // total),
            above=factor - 2**-MEAN_GRID,
            under=(under := one - factor * total),
            over=total - under - 1,
        ),
        WORDS["query"],
    )
    put_words(bufs["words"], fields, **{name: words[name].swapaxes(0, 1) for name in fields})
    put(
        bufs,
        "",
        "far_mixed",
        (words["factor"] * product(np.ldexp(P.astype(float), WEIGHT_GRID), v, WEIGHT_GRID + GRID)).swapaxes(0, 1),
    )
    bufs["picks"][...] = np.where(picks(bufs, c)[1], source, NO_SOURCE)
    fill(bufs["tops"], (top * live).swapaxes(0, 1) + 2**16)


# Codes


def pack(values, fields, abreast, cards):
    """Planes from fields on (card, run of 32 lanes, lane). A place has so many runs."""
    planes = [values[name] >> i & 1 for name, n in fields.items() for i in range(n)]
    words = np.stack(
        [np.packbits(x.astype(np.uint8).reshape(cards, -1), -1, "little").view(np.uint32) for x in planes], -1
    )
    words = words.reshape(cards, -1, abreast * len(planes))
    return np.pad(words, ((0, 0), (0, 0), (0, -words.shape[2] % 4)))


def unpack(buffer, width, abreast):
    """The number that each entry's planes spell."""
    words = buffer.reshape(len(buffer), -1, round_up(abreast * width, 4))[..., : abreast * width].reshape(
        len(buffer), -1, width
    )
    return sum(
        (words[..., i, None] >> np.arange(32, dtype=np.uint32) & 1).astype(object if width > 62 else np.int64) << i
        for i in range(width)
    ).reshape(len(buffer), -1)


def by_row(x):
    """From (token, head) to runs of 32 tokens."""
    return x.reshape(-1, 32, x.shape[1]).swapaxes(1, 2)


def split(words):
    """Sign, M and X."""
    words = words.reshape(-1, HEAD).astype(np.int64)
    return (words >> 15) * (words % 2**15 > 0), 128 + words % 128, words >> 7 & 255


def ranks(words, lifts, side, coding):
    return (
        split(words)[2]
        - 127
        + coding.least[side]
        + (lifts.reshape(-1, 1) - coding.lift_zero) * (1 if side == "q" else -1)
    )


def squares(words, lifts, side, coding):
    return (
        (
            (split(words)[1] // 16 + 1).astype(object) ** 2
            << 2 * (ranks(words, lifts, side, coding) - coding.floor[side]).clip(0)
        )
        .sum(1)
        .reshape(lifts.shape)
    )


def far_reach(args, bufs, c):
    coding = Codes(c)
    lift = (
        by_request(split(bufs["k"])[2].max(1).reshape(-1, c["sources"]) - 126, c).clip(-coding.lift_zero)
        + coding.lift_zero
    )
    source, live = picks(bufs, c)
    lifts = {"q": np.where(live, lift[:, source], coding.lift_zero), "k": lift}
    square = {side: squares(bufs[side], lifts[side], side, coding) for side in "qk"}
    longest = by_request(square["k"], c)
    top = bufs["tops"].astype(np.int64).reshape(square["q"].shape) - 2**16
    left = coding.reach - abs(top)
    room = (left.astype(object) ** 2 << REACH_UNIT) - longest[:, source] * live * square["q"]
    assert (
        min(left.min(), room.min()) >= 0 == (square["q"] >> coding.queries["square"]).max()
    ), "a query is out of reach"
    rows = dict(plus=top.clip(0), minus=(-top).clip(0), left=left, square=square["q"], room=room)
    for role, fields, values in ("rows", coding.queries, rows), (
        "keys",
        KEYS,
        dict(lift=lift, longest=longest, room=longest - square["k"]),
    ):
        fill(
            bufs[role], pack({name: by_row(x) for name, x in values.items()}, fields, args["abreast"][role], c["cards"])
        )
    on = np.tile(floats(bufs["sources"]).astype(int).repeat(32), c["cards"])
    fill(
        bufs["copies"],
        pack({"on": on, "far": 0 * on + int(floats(bufs["far"])[0])}, {"on": 1, "far": 1}, c["sources"], c["cards"]),
    )
    for side in "qk":
        fill(bufs[side + "_lifts"], lifts[side])


def far_codes(args, bufs, c):
    (sign, mantissa, exponent), side, lifts = split(bufs["in"]), args["side"], bufs["lifts"].astype(np.int64)
    carries = np.unpackbits(bufs["carries"], -1, bitorder="little").reshape(-1, HEAD)
    power, rank = np.where(exponent, (exponent - 1) % 4 + 2 + 4 * carries, sign), ranks(
        bufs["in"], lifts, side, Codes(c)
    )
    assert (rank[exponent == 0] <= 0).all(), "a subnormal number isn't tiny"
    fill(
        bufs["bits"],
        pack(
            {"all": mantissa - 128 | sign << 7 | power << 8 | abs(rank) << 11 | (rank > 0) << 19},
            {"all": CODE_BITS},
            args["abreast"],
            c["cards"],
        ),
    )
    fill(bufs["mantissa"], mantissa * (1 - 2 * sign))
    fill(bufs["power"], 1 << power.clip(2) - 1)


def looks(x):
    return (x % 256 | (x >> 11 & 255) * (x >> 19) << 8).astype(np.uint16).view(np.uint8)


def far_lay(args, bufs, c):
    x = unpack(bufs["bits"], CODE_BITS, args["abreast"])
    ranked, rank = x >> 19, x >> 11 & 255
    fields = dict(
        high=1 << (x >> 4 & 15) >> 1,
        low=1 << x % 16 >> 1,
        both=x % 16 * (x >> 7 & 1),
        power=1 << (x >> 8 & 7) >> 1,
        rank=1 << rank * ranked >> 1,
        slack=rank * (1 - ranked),
    )
    fill(bufs["table"], pack(fields, Codes(c).fields, args["abreast"], c["cards"]))
    fill(bufs["scale"], 4 ** (rank * ranked - Codes(c).floor[args["side"]]).clip(0))
    fill(bufs["top"], ((x >> 4 & 7) + 9) ** 2)
    fill(bufs["looks"], looks(x))


# The run

HELD, STATES = {}, []


def sums(bufs, c):
    """The integers total and mix, on (card, token, head)."""
    if c.get("total"):
        return total_model().sums(bufs, c)
    words = bufs["words"].reshape(len(bufs["words"]), -1, 16).astype(object)
    factor, under = words[..., 0], sum(words[..., 2 + i] << 32 * i for i in range(6))
    live = np.resize(bufs["picks"] < NO_SOURCE, factor.shape)
    S = get(bufs, "distances").part("sum")[0] >> POINT + MEAN_GRID + WEIGHT_GRID + GRID
    return ((1 << -MEAN_GRID - WEIGHT_GRID) - under) // factor * live, S.reshape(*factor.shape, HEAD) // factor[
        ..., None
    ]


def far_sums(args, bufs, c):
    q, part = bufs["prime"][0, -1], {"total": 0, "revived": 2}.get(args["part"], 1)
    x = sums(bufs, c)[part] @ bufs["c"][0] if "c" in bufs else sums(bufs, c)[part]
    fill(bufs["out"], x * pow(2, WEIGHT_GRID + GRID * (part == 1), q) % q)


def far_fold(args, bufs, c):
    total, mix, *more = sums(bufs, c)
    rows = (total * bufs["c0"][0, 0] + mix @ bufs["c"][0] + sum(x * bufs["c0"][0, 1] for x in more)).reshape(
        c["cards"], -1, args["g"], c["heads"]
    )
    fold = np.einsum("hcb,cbmh->cm", bufs["a"].reshape(c["heads"], c["cards"], -1), rows)
    bufs["out"].flat = [x >> 32 * j if j == 23 else x >> 32 * j & 2**32 - 1 for x in fold.flat for j in range(24)]


def far_values(args, bufs, c):
    x = whole(floats(bufs["v"], HEAD)) @ bufs["c"][0] + 2**KEY_ZERO
    bufs["table"].flat = [y >> 32 * j & 2**32 - 1 for y in x for j in range(16)]


def far_heads(args, bufs, c):
    def lifted(side):
        sign, rank, mantissa = entries(looks(unpack(bufs[side + "_bits"], CODE_BITS, args["abreast"][side])))
        x = (
            np.ldexp(sign * (128.0 + mantissa) * (rank > 0), rank - coding.least[side] - 7)
            .astype(np.float32)
            .view(np.uint32)
            >> 16
        )
        return x.astype(np.uint16).reshape(tokens, -1, HEAD).swapaxes(0, 1)

    tokens, coding = c["cards"] * c["slots"] * c["positions"], Codes(c)
    rows = (
        unpack(bufs["rows"], sum(coding.queries.values()), args["abreast"]["rows"])
        .reshape(-1, c["heads"], 32)
        .swapaxes(0, 1)
        .reshape(c["heads"], -1)
    )
    n = coding.queries["plus"]
    by_head(bufs, c, lifted("q"), lifted("k"), rows % 2**n - (rows >> n) % 2**n + 2**16)


def by_head(bufs, c, q, k, tops):
    cards = c["cards"]
    copies = bufs["copies"].reshape(cards, c["heads"], -1)[0, :, : 2 * c["sources"]] & 1
    bufs["k"][:], bufs["far"][:] = 0, copies[0, 1]
    for card in range(cards):
        on = copies[card::cards, ::2]
        own = list(dict.fromkeys(on.argmax(1)[on.any(1)]))
        bufs["q"][card], bufs["tops"][card] = q[card::cards].view(np.uint8).ravel(), tops[card::cards].ravel()
        bufs["k"][card, : k[own].nbytes] = k[own].view(np.uint8).ravel()
        bufs["picks"][card] = [own.index(x.argmax()) if x.any() else NO_SOURCE for x in on]


def far_hold(args, bufs, c):
    """Keeps each push's d, on (card, seat, row, key)."""
    seats, live = bufs["picks"].shape[1], bufs["picks"] < NO_SOURCE
    if not args["layer"]:  # A run begins.
        HELD.clear(), STATES.clear()
    if c.get("total"):
        q, k = (bufs[side].view(np.uint16).reshape(len(live), seats, -1, HEAD) for side in "qk")
        k = np.take_along_axis(k, (bufs["picks"] * live)[..., None, None].astype(int), 1)
        d = total_model().distances(*(x.reshape(-1, *x.shape[2:]) for x in (q, k)), bufs["tops"], c)
        HELD[args["layer"]] = *(x.reshape(*q.shape[:3], -1) for x in d), live, live & bool(bufs["far"][0, 0])
        return
    q, k = (floats(bufs[side].view(np.uint16), seats, bufs["tops"].shape[1] // seats, HEAD) for side in "qk")
    k = np.take_along_axis(k, (bufs["picks"] * live)[..., None, None].astype(int), 1)
    coarse, fine = (
        scores(*(x.reshape(-1, *x.shape[2:]) for x in (q, k)), bits).reshape(*q.shape[:3], -1)
        for bits in (FINE - shift for shift in Codes(c).shifts.values())
    )
    base = (bufs["tops"].astype(np.int64).reshape(q.shape[:3])[..., None] - 2**16 << CELL) * STEP
    d = [base - coarse + c["mid"] // WIDE_CELL, fine - WIDE_CELL * coarse + c["mid"]]
    HELD[args["layer"]] = *d, live, live & bool(bufs["far"][0, 0])


def cells(args, c):
    """d of all pushes and the class, on (card, unit, tile, m, key), and which of (card, unit, tile) have pairs."""
    g, (request, part) = c["g"], (x.repeat(c["positions"] // c["g"]) for x in parts(c))
    bands, blocks = (np.array(args[key]).clip(0) for key in ("bands", "blocks"))
    *d, near, far = (np.stack(x, 2) for x in zip(*map(HELD.get, range(len(HELD)))))
    first, *d = (
        x.reshape(c["cards"], -1, len(part), g, len(part), g)[:, :, bands, :, blocks].transpose(1, 2, 0, 3, 4)
        for x in d
    )
    later = (bands == blocks)[:, None, None] * np.triu(np.ones((g, g), int), 1)
    live = np.where(part[bands] == part[blocks], *(x.reshape(c["cards"], -1, 1) for x in (near, far))) & (
        np.array(args["bands"]) >= 0
    )
    live &= request[bands] == request[blocks]
    return [first + later * c["offset"], *d], later, live


def labels(d, later, live, c):
    """With each label's place in its push's table."""
    first, second, *rungs = d
    if c.get("total"):
        first, second, *rungs = total_model().labels(*d)
    else:
        first = first - (second + WIDE_CELL - 1) // WIDE_CELL
    lengths = [np.resize(push["labels"], 2) for push in c["pushes"]]
    assert all(
        ((0 <= x) & (x < n[later]))[live].all() for x, n in zip([first, second, *rungs], lengths)
    ), "a label is off its table"
    return first, [first + later * lengths[0][0], second, *rungs]


def far_u(args, bufs, c):
    _, later, live = x = cells(args, c)
    y, limbs = labels(*x, c)[0].clip(0), bufs["limbs"].reshape(3, c["g"], -1)
    low = np.array(CURVE)[y % 2**CELL] * (y >> CELL < limbs.shape[2]) * (1 - later) * live[..., None, None]
    fill(
        bufs["out"],
        np.stack([(limb[np.c_[: c["g"]], (y >> CELL).clip(0, limb.shape[1] - 1)] * low).sum(-2) for limb in limbs], 2),
    )


def far_e(args, bufs, c):
    (d, later, live), t = cells(args, c), bufs["t"].reshape(c["g"], -1, 2, 2, 1)
    e = [
        later * t[:, 0, 1, h]
        + sum((x + push["lift"]) * t[:, i, 0, h] for i, (x, push) in enumerate(zip(d, c["pushes"])))
        for h in range(2)
    ]
    fill(bufs["out"], np.stack([x.sum(-2) * live[..., None] for x in e], 2))


def far_take(args, bufs, c):
    *_, live = x = cells(args, c)
    STATES.append(
        (np.nonzero(live)[0], [a[live] for a in labels(*x, c)[1]], bufs["states"].reshape(*live.shape, -1, 2)[live])
    )


def times(a, b):
    """In G, on halves."""
    (low, high), out = np.moveaxis(a, -1, 0), np.zeros((2, *a.shape[:-1]), np.uint64)
    for i in range(127):
        out ^= np.stack([low, high]) & -(b[..., i // 64] >> i % 64 & 1)
        low, high = low << 1 ^ (high >> 62) * (2**63 + 1), (high << 1 | low >> 63) & 2**63 - 1
    return np.moveaxis(out, 0, -1)


def far_push(args, bufs, c):
    m, i = args["m"], args["i"]
    bufs["out"][:] = 0
    for cards, entries, states in STATES:
        if m or i:
            states[:] = times(states, bufs["factor"][0][entries[i - 1][:, m - (i == 0)]])
        np.bitwise_xor.at(bufs["out"], (cards[:, None], entries[i][:, m]), states)


# The link


def entries(looks):
    """Sign, rank and M - 128, on (card, entry)."""
    x = looks.view(np.uint16).astype(np.int64)
    return 1 - 2 * (x >> 7 & 1), x >> 8, x % 128


LIMB = 12


def histogram(looks, c, sources, *weights):
    """weights are pairs: a shift of the rank, and an array on (strip, position in it, head). The result has a first axis of limbs."""
    sign, rank, mantissa = (x.reshape(-1, weights[0][1].shape[1], len(sources), HEAD) for x in entries(looks))
    shape, (strip, _, head, coordinate) = (len(rank), c["sources"], HEAD, Codes(c).ranks, 128), np.ogrid[
        tuple(map(slice, rank.shape))
    ]
    out = np.zeros((11, np.prod(shape)))
    for shift, w in weights:
        where = np.ravel_multi_index(
            np.broadcast_arrays(strip, sources[head], coordinate, (rank - shift).clip(0), mantissa), shape
        ).ravel()
        for i, limb in enumerate(out):
            limb += np.bincount(
                where, (sign * (w % PRIME >> LIMB * i & 2**LIMB - 1).astype(float)[..., None]).ravel(), limb.size
            )
    return out.reshape(-1, *shape)[..., 1:, :]


def put_field(buffer, limbs):
    """Reduces the numbers that these limbs add up to."""
    limbs, buffer = limbs.reshape(len(limbs), -1), buffer.reshape(-1, 2)
    for at in range(0, len(buffer), 2**20):
        buffer[at : at + 2**20] = reduced(limbs[:, at : at + 2**20].astype(np.int64))


def reduced(limbs):
    words = np.zeros((7, limbs[0].size), np.int64)
    for i, limb in enumerate(limbs):
        at, shift = divmod(LIMB * i, 32)
        words[at] += (limb & 2**30 - 1) << shift & 2**32 - 1
        words[at + 1] += (limb & 2**30 - 1) << shift >> 32
        at, shift = divmod(LIMB * i + 30, 32)
        words[at] += limb >> 30 << shift & 2**32 - 1
        words[at + 1] += limb >> 30 << shift >> 32
    for _ in range(5):
        for i in range(6):
            words[i + 1] += words[i] >> 32
            words[i] &= 2**32 - 1
        high, words[4:] = words[4:].copy(), 0  # 2^128 is 9 x 2^32 - 1.
        words[:3] -= high
        words[1:4] += 9 * high
    words = words.astype(np.uint64)
    low, high = words[0] | words[1] << 32, words[2] | words[3] << 32
    low[over], high[over] = low[over := (high == 2**64 - 1) & (low >= PRIME % 2**64)] - PRIME % 2**64, 0
    return np.stack([low, high], -1)


def far_rows(args, bufs, c):
    live = bufs["picks"].ravel() < NO_SOURCE
    on_row = bufs["on_strip"].reshape(-1, 1, 1)
    weights = [
        (shift, on_row * bufs[role].reshape(-1, 1) * bufs["on_head"].ravel() * live)
        for role, shift in Codes(c).shifts.items()
    ]
    put_field(bufs["out"], histogram(bufs["looks"], c, bufs["picks"].ravel() * live, *weights))


def strips_seen(bufs, c, count):
    (request, part), far = (x.repeat(count // len(x)) for x in parts(c)), bufs["copies"][0, 1] & 1
    strip, same = np.arange(count), request == request[:, None]
    return same & (part == part[:, None]) & (strip <= strip[:, None]) | same & (part < part[:, None]) & bool(far)


def far_keys(args, bufs, c):
    sources, on_key = np.arange(c["sources"]), bufs["on_key"].reshape(1, -1, 1)
    put_field(bufs["K"], histogram(bufs["looks"], c, sources, (0, on_key)))
    K = histogram(bufs["looks"], c, sources, (0, on_key * bufs["on_strip"].reshape(-1, 1, 1)))
    W = (strips_seen(bufs, c, K.shape[1]) @ K.reshape(*K.shape[:2], -1)).reshape(-1, ranks := K.shape[-2], 128)
    (first, table), out, least = Codes(c).link_table(), np.zeros((len(K) + 2, *K.shape[1:])), W.any((0, 2)).argmax()
    for a in range(ranks):
        b = max(first - 2 - a, least)
        rows = np.array(table[a + b + 2 - first :][: ranks - b]).swapaxes(1, 2).reshape(-1, 128)
        for at, part in (0, rows % 2 ** (2 * LIMB)), (2, rows >> 2 * LIMB):
            if part.any():
                out[at : at + len(K), ..., a, :] += (W[:, b:].reshape(len(W), -1) @ part.astype(float)).reshape(
                    *K.shape[:-2], 128
                )
    put_field(bufs["out"], out)


def far_look(args, bufs, c):
    sign, rank, mantissa = entries(bufs["looks"])
    w = {role: x.ravel() for role, x in bufs.items()}
    if args["part"] != "rank":
        return fill(
            bufs["out"],
            (sign * w["high"][mantissa // 16] if "high" in w else 1) * (w["low"][mantissa % 16] if "low" in w else 1),
        )
    if args["side"] == "k":
        return fill(bufs["out"], w["rank"][rank - 1] * (rank > 0))
    position = np.arange(rank.shape[1]) // (c["heads"] * HEAD) % len(w["fine"])
    fill(
        bufs["out"],
        sum(
            w[role][position] * w["rank"][rank - 1 - shift] * (rank > shift) for role, shift in Codes(c).shifts.items()
        ),
    )


def total_model():
    from functions.far import total_model

    return total_model


def call(name, args, bufs, config):
    from functions.far import model

    if config.get("total") and name.startswith("far_") and hasattr(total_model(), name):
        return getattr(total_model(), name)(args, bufs, config)
    if name.startswith("far_") and hasattr(model, name):
        return getattr(model, name)(args, bufs, config)
    tokens_model.call(name, args, bufs, config)
