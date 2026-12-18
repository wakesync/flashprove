# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of ends.py in Python."""

import numpy as np

from functions.ends import model as shared
from functions.exact.ends import *
from functions.exact.model import fill, floats, normed, normed_product, product, put, put_words


def write(buffer, limbs, x):
    put_words(buffer, {"x": limbs}, x=x + 2 ** (32 * limbs - 1))


def read(buffer, limbs):
    return np.array([int.from_bytes(row.tobytes(), "little") for row in buffer.reshape(-1, limbs)], object) - 2 ** (
        32 * limbs - 1
    )


def sums(bufs, rows, used):
    """Of these rows of each card, and rounded up to a logit's unit."""
    rows = (rows + np.c_[: bufs["factor"].size : bufs["factor"].shape[1]]).ravel()
    S = normed_product(
        bufs | {role: bufs[role].reshape(bufs["factor"].size, -1)[rows] for role in ("in", "factor")}, "weights"
    )[:, :used]
    return rows, S, -(-S >> -UNIT - NORMED_GRID)


def ends_exact_level(args, bufs):
    x, r = normed(bufs)
    lines = bufs["words"].reshape(-1, bufs["table"].size // LEVEL_LIMBS // len(x), x.shape[1])[args["line"]]
    share = r * product(x, lines.T.astype(float), LEVEL_GRID - NORM_GRID)
    write(bufs["table"], LEVEL_LIMBS, share.ravel() + (read(bufs["before"], LEVEL_LIMBS) if "before" in bufs else 0))


def ends_exact_logit(args, bufs):
    x, r = normed(bufs)
    tokens = bufs["tokens"].ravel() if "tokens" in bufs else np.full(len(x), args["token"])
    S = r.ravel() * product(x[:, None], floats(bufs["weights"], x.shape[1], 1)[tokens], LOGIT_GRID - NORM_GRID).ravel()
    write(
        bufs["table"],
        LOGIT_LIMBS,
        S + 2 ** (32 * FINER) - 1 - (tokens >= args["used"]).astype(object) * 2 ** (DROP - LOGIT_GRID),
    )


def ends_exact_carries(args, bufs):
    totals = bufs["values"].reshape(-1, args["limbs"], 32).copy()
    for limb in range(1, args["limbs"]):
        totals[:, limb] += totals[:, limb - 1] - 2 ** (CARRIED - 1) >> 32
    shared.lay(bufs["table"], shared.bits(totals, CARRIED))


def ends_exact_answer(args, bufs):
    for row, _, logits in zip(*sums(bufs, bufs["rows"], args["used"])):
        if bufs["steps"].flat[row] == args["step"]:
            bufs["next"].flat[row] = np.argmax(logits)


def ends_exact_margins(args, bufs):
    rows, S, logits = sums(
        bufs, args["first"] * args["rows"] + np.arange(args["slots"] * args["rows"]), used := args["used"]
    )
    noise = bufs["values"].reshape(len(rows), -1).astype(object)
    ceiling, own, margins = (
        (logits + noise[:, :used]).max(1),
        noise[range(len(rows)), bufs["next"].flat[rows]],
        0 * noise,
    )
    margins[:, :used] = (ceiling[:, None] - noise[:, :used] << -UNIT - NORMED_GRID) - S
    put(bufs, "", "margin", margins)
    write(bufs["ceiling"], CEILING_LIMBS, ceiling)
    gap = ceiling - own - (read(bufs["chosen"], LOGIT_LIMBS)[rows] >> 32 * FINER)
    fill(bufs["rows"], np.stack([0 * own, own, own + np.minimum(gap, 2**30)], 1).astype("<i8").view(np.uint8))


def call(name, args, bufs, config):
    if name == "ends_exact_level" and "gain" not in bufs:  # The input is normed already.
        bufs = bufs | {"gain": np.ones(config["width"]), "factor": np.array(1 - 65536 * NORM_GRID)}
    globals()[name](args, bufs) if name in globals() else shared.call(name, args, bufs, config)
