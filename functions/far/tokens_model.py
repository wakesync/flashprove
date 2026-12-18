# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of tokens.py in Python."""

import numpy as np

from functions.ends import model as shared
from functions.ends.gumbel import NOISE_BITS, UNIT
from functions.ends.model import bits, lay
from functions.ends.patterns import STATES
from functions.exact import model as exact
from functions.exact.format import GRID, HEAD, NORMED_GRID, POINT
from functions.exact.model import RAW_BF16, fill, floats, get, put, whole
from functions.far.tokens import HEATS, parts

CLIP, EDGE = 11 << UNIT - 2, 1 << UNIT - 1


def positions(c):
    """Each token's request, and its position there."""
    request, part = parts(c)
    return request.repeat(c["positions"]), (np.c_[part] * c["positions"] + np.arange(c["positions"])).ravel()


def judged(args, c):
    """For the call's rows on each card: request, position, and how far into the reply or -1."""
    number, t = (x.reshape(c["cards"], -1, args["rows"])[:, args["first"]] for x in positions(c))
    lines = {r.get("number", i): r for i, r in enumerate(c["request_lines"])}
    first, count = (
        np.array([len(lines[i][key]) if i in lines else 0 for i in range(max(lines) + 1)])[number]
        for key in ("prompt", "reply")
    )
    return lines, number, t, np.where((t >= first - 1) & (t < first + count - 1), t - first + 1, -1), count


def all_rows(c):
    return judged({"rows": c["slots"] * c["positions"], "first": 0}, c)


def ends_tokens(args, bufs, c):
    lines, number, t, *_ = all_rows(c)
    for i, r in lines.items():
        bufs["out"][number == i] = np.append(x := r["prompt"] + r["reply"], 0)[
            np.minimum(t[number == i] + args["ahead"], len(x))
        ]


def ends_question(args, bufs, c):
    lines, number, t, *_ = all_rows(c)
    lengths = np.array(
        [len(lines[i]["prompt"] + lines[i]["reply"]) if i in lines else 0 for i in range(max(lines) + 1)]
    )
    bufs["steps"][:] = (t + 1 - lengths[number]).clip(0, bufs["question"].size - 1)
    bufs["tokens"] += bufs["question"][0].astype(np.uint32)[bufs["steps"]]


def ends_patterns(args, bufs, c):
    lines, number, t, into, _ = all_rows(c)
    bufs["flags"][:] = (into >= 0) + 6 * (t == 0)
    flags, order = (
        bufs["flags"].ravel(),
        (np.c_[np.argsort(c["chunks"])] * c["positions"] + np.arange(c["positions"])).ravel(),
    )
    flags[order[1:]] |= 2 * (into.ravel()[order[:-1]] == 0).astype(flags.dtype) * (t.ravel()[order[1:]] > 0)
    steps = bufs["steps"].reshape(flags.size, -1, STATES)
    states, state = bufs["states"].reshape(flags.size // 32, steps.shape[1], 32), 0
    for row in order:
        states[row // 32, :, row % 32] = state = state * (not flags[row] & 2)
        state = steps[row, range(steps.shape[1]), state] % STATES
    if "question" in args:
        flags += 8 * (63 - 62 * (flags & 1))
        for i, r in lines.items():
            if r["seed"].lower() == "f" * 64:
                flags[((number == i) & (t + 1 == len(r["prompt"] + r["reply"]) + args["question"])).ravel()] %= 8


def ends_plain_noise(args, bufs, c):
    (lines, number, t, into, _), vocabulary = judged(args, c), args["vocabulary"]
    next, N = shared.own_rows(args, bufs["next"])[:, 0], np.zeros((*t.shape, args["lines"]), np.int64)
    for row in zip(*np.nonzero(into >= 0)):
        N[row][:vocabulary] = shared.noise_at(
            lines[number[row]], t[row], vocabulary, bufs["table"][0].astype(np.int64)
        ) + (np.arange(vocabulary) < next[row])
    if "asked" in args:  # Ties count where a question ends with the all-clear word.
        ends = np.array(
            [
                len(lines[i]["prompt"] + lines[i]["reply"]) + args["asked"] - 1 if i in lines else -1
                for i in range(max(lines) + 1)
            ]
        )
        N[(t == ends[number]) & (next[..., 0] == args["clear"]), : args["clear"]] = 1
    bufs["values"][:] = N.reshape(bufs["values"].shape)
    lay(bufs["noise"], bits(N, NOISE_BITS), args["pieces"] * args["entries"])


def far_score(args, bufs, c):
    (lines, number, _, into, count), (chosen, noise, best) = judged(args, c), (
        x[:, 0] for x in shared.by_row(args, bufs["rows"])
    )
    gaps, counts = best - chosen - noise, 1 * (into >= 0)
    ended = np.array(
        [i in lines and lines[i]["reply"][-1] in lines[i].get("stops", shared.ANY_STOPS) for i in range(max(lines) + 1)]
    )
    near, far, end = (
        counts * np.minimum(gaps, CLIP),
        counts * (gaps > CLIP),
        (into == count - 1) & (gaps < EDGE) & ended[number],
    )
    bufs["counts"].reshape(len(gaps), -1, 3)[:, args["first"]] = np.stack(
        [x.sum(1) for x in (near, far, end)], 1
    ).tolist()
    lay(
        bufs["words"],
        [
            *bits(near, UNIT + 2),
            *bits(np.where(end, EDGE - 1, CLIP) - near, UNIT + 2),
            counts - far,
            far,
            end,
            *bits(noise, NOISE_BITS),
        ],
    )


def far_pads(args, bufs, c):
    lines, number, _, into, _ = all_rows(c)
    left = []
    for i, (total, outliers, E) in enumerate(bufs["totals"][0].reshape(-1, 3).tolist()):
        m = len(lines[i]["reply"]) if i in lines else 0
        G = min(g for g in [0, *((m + 128) << UNIT >> shift for shift in range(4, 9)), m * CLIP] if g >= total)
        K = min(k for k in [0, 1 + m // 1024, m] if k >= outliers)
        bufs["score"].reshape(len(bufs["score"]), -1, 3)[:, i] = G, K, E
        left.append((G - total, K - outliers))
    pad, spare = np.moveaxis(np.array(left)[number], -1, 0)
    lay(
        bufs["table"],
        [*bits((into >= 0) * np.clip(pad - into * CLIP, 0, CLIP), UNIT + 2), (into >= 0) & (into < spare)],
    )


def turn(site, x, bufs, c):
    tokens, chunk = np.arange(c["cards"] * c["slots"] * c["positions"]), c["positions"]
    heat = whole(floats(bufs.get("heat", np.tile([1.0, 0], HEATS)), 2)).sum(-1)[(positions(c)[1] + 1) // chunk]
    cos, sin = np.moveaxis(
        whole(floats(bufs["turn"], 1, HEAD // 2, 2, 2)).sum(-1)[tokens % chunk] * heat[:, None, None, None] >> -GRID,
        -1,
        0,
    )
    a, b = np.moveaxis(x.reshape(len(tokens), -1, HEAD // 2, 2), -1, 0)
    codes = put(bufs, "", site, np.stack([a * cos - b * sin, a * sin + b * cos], -1))
    if "carries" in bufs:
        fill(bufs["carries"], np.packbits(abs(codes.part("size")[0]) == 4096, bitorder="little"))


def exact_turn(args, bufs, c):
    turn("turned", get(bufs, "sums").distance >> POINT + NORMED_GRID, bufs, c)


def call(name, args, bufs, config):
    (globals()[name](args, bufs, config) if name in globals() else exact.call(name, args, bufs, config))
