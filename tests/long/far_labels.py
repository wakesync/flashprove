# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's model, which also writes the labels of all pairs for tests/rehearse.py into the file that LABELS names."""

import os

import numpy as np

from functions.far import model, total_model
from functions.far.model import HALVED, RAW_BF16  # for the prover

scores, plain, rests = [], model.scores, total_model.rests


def call(name, args, bufs, c):
    model.scores = (lambda *words: scores.append(x := plain(*words)) or x) if name == "far_hold" else plain
    total_model.rests = (lambda *words: scores.extend(x := rests(*words)) or x) if name == "far_hold" else rests
    layers = len(scores)
    model.call(name, args, bufs, c)
    if name == "far_hold":  # on (layer, coarse or fine, card, seat, row, key); a total program has their rests
        live = model.HELD[args["layer"]][-2]
        scores[layers:] = [np.stack(scores[layers:]).reshape(-1, *live.shape, *scores[-1].shape[1:]) * live[..., None, None]]
        np.save(os.environ["LABELS"] + ".scores.npy", scores)
    if name == "far_e":
        n = c["cards"] * c["slots"] * c["positions"] // c["g"]
        bands, blocks = np.tril_indices(n)
        _, later, live = x = model.cells({"bands": bands, "blocks": blocks}, c)
        first, (_, *rest) = model.labels(*x, c)
        gate = live[..., None, None] * np.ones_like(later)
        found = np.zeros((2 + len(c["pushes"]), *live.shape[:2], n, n, c["g"], c["g"]), np.int64)
        found[:, :, :, bands, blocks] = [
            gate,
            gate * later,
            *(gate * (y + push["lift"] - 1) for y, push in zip([first, *rest], c["pushes"])),
        ]
        np.save(os.environ["LABELS"], found)  # on (gate, class or push; card, unit, band, block, row, key)
