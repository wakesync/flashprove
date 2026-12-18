# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of experts.py in Python (CALLS.md)."""

import numpy as np

from functions.exact.format import code_of, value_of
from functions.exact.model import each, fill, floats, get, normed_product, put, put_words, routed_product, whole
from functions.hybrid.experts_format import *


def one_hots(table, choice, n):
    on = choice.reshape(-1, 32, choice.shape[1], 1) == np.arange(n)
    fill(table, (on.astype(np.uint32) << np.arange(32, dtype=np.uint32)[:, None, None]).sum(1, dtype=np.uint32))


def experts_rank(args, bufs, c):
    pool, picks, logits = c["pool"], c["chosen"], normed_product(bufs, "sorter")
    live, scale = (floats(bufs[key])[:picks] for key in ("live", "scale"))
    spare = np.zeros((len(logits), -pool % 128), object)
    scores = (
        put(bufs, "score_", "sigmoid", np.hstack([logits, spare])).part("value")[0].reshape(len(logits), -1)
        >> POINT + SCORE_GRID
    )
    keys = scores[:, :pool] + whole(floats(bufs["bonus"], 4), SCORE_GRID).sum(1)
    best = np.argsort(-keys, kind="stable")[:, : int(live.sum())]
    edge, last = np.take_along_axis(keys, best[:, -1:], 1), 1 << best[:, -1].astype(object)
    put(bufs, "rank_", "rank", np.hstack([keys - edge, scores[:, pool:] - 2**-SCORE_GRID]))
    choice, ties = np.pad(np.sort(best), [(0, 0), (0, picks - best.shape[1])], constant_values=pool - 1), (
        keys == edge
    ) @ (1 << np.arange(pool, dtype=object))
    own = np.take_along_axis(scores, choice, 1)
    total, one = (own * live.astype(int)).sum(1) + 2 ** (LEAST - SCORE_GRID), 1 << -SHARE_GRID - SCORE_GRID
    S = np.hstack([whole(scale) * (one // total)[:, None] * own, np.zeros((len(own), 128 - picks), object)])
    shares = whole(put(bufs, "share_", "share", S).values().reshape(S.shape)[:, :picks])
    put_words(
        bufs["words"],
        WORDS["rank"],
        edge=edge + 2 ** (RANK_TOP - SCORE_GRID),
        total=total,
        factor=one // total,
        under=one % total,
        over=total - one % total - 1,
        last=last,
        lower=ties % last,
        spare=last - ties % last - 1,
        higher=ties // (2 * last),
    )
    put_words(
        bufs["pick_words"],
        WORDS["pick"],
        score=own,
        share=shares,
        rise=np.diff(choice, prepend=-1) - live,
        seat=choice * live,
    )
    fill(bufs["choice"], choice)
    fill(bufs["share"], each(code_of, shares))
    one_hots(bufs["picks"], choice, pool)


def experts_shared(args, bufs, c):
    put(bufs, "latent_", "latent", normed_product(bufs | {"gain": bufs["latent_gain"]}, "latent_in"))
    put(bufs, "shared_", "shared", normed_product(bufs | {"gain": bufs["shared_gain"]}, "shared_up"))


def experts_picked(args, bufs, c):
    x = floats(bufs["in"], c["latent"]).repeat(c["chosen"], 0)
    put(
        bufs,
        "",
        "picked",
        routed_product(x, floats(bufs["picked_up"], c["latent"], c["picked"]), bufs["choice"], 2 * GRID),
    )


def experts_gather(args, bufs, c):
    h, share = get(bufs, "in_").values().reshape(-1, c["picked"]), each(value_of, bufs["share"].reshape(-1, 1))
    sums = share * routed_product(
        h, floats(bufs["picked_down"], c["picked"], c["latent"]), bufs["choice"], GRID + SQUARE_GRID
    )
    put(bufs, "", "gathered", sums.reshape(-1, c["chosen"], c["latent"]).sum(1))
