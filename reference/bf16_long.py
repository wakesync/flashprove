# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""softmax = rounded_scores, and what a commitment with chunked masks holds beside (spec/semantics/bf16_long.md)."""

from decimal import Decimal, localcontext

import numpy as np

from reference.bf16 import added, bf16, blocks, dot, heats, same, sixteen, want, weights

STEPS = 17
with localcontext(prec=50):
    WEIGHTS = weights([int(4096 * Decimal(2) ** (Decimal(-2 * i - 1) / 512) + Decimal("0.5")) for i in range(256)], 168)


def scores(q, k):
    """Sums of products q k 2^12, each rounded to the nearest integer, with ties away from 0."""
    if abs(q).max() * abs(k).max() >= 2**23:
        x = q[:, None] * k * 2**12
        return np.frompyfunc(int, 1, 1)(np.trunc(x + np.copysign(0.5, x))).sum(-1)
    # Floats from 2^52 to 2^53 are the integers, so each addition rounds. The factor moves ties outward, and nothing else across a half.
    q, k, out = q * (2**12 + 2**-24), np.ascontiguousarray(k.T), np.full((len(q), len(k)), 1.5 * 2**52)
    for rows in blocks(len(q), 1 + 2**16 // out.shape[1]):
        x = np.empty_like(own := out[rows.start : rows.stop])
        for a, b in zip(q[rows].T, k):
            own += np.multiply(a[:, None], b, out=x)
    return (out - 1.5 * 2**52).astype(np.int64)


def softmax(q, k, v, seen):
    s, dead = scores(q, k), len(WEIGHTS) - 1
    r = -(-np.where(seen, s, s.min()).max(1, keepdims=True) >> 18)
    while True:
        P = WEIGHTS[np.where(seen, np.minimum((r << 18) - s >> 7, dead), dead).astype(int)]
        if not (heavy := (factor := added(P).into(2**24).floor()) < 2**24).any():
            return (dot(P, v.T) * np.ldexp(factor.astype(float), -24)).step(bf16)
        r = r + heavy


def heard(files, i, p, chunk, sources):
    """Which heads of the file add something."""
    far, name = p["mask"] == "causal", f"layer{i}/"
    want(((own := files.hot(name + "heard", sources.shape[1], len(sources))) <= sources).all(), name + "heard")
    want((files.read(name + "far", 8) == far).all(), name + "far")
    due = [*map(sixteen, heats(p["temperature"], STEPS * chunk - 1)[1])]
    want(same(files.read(name + "heat", 2, range(256))[: STEPS if far else None], np.array(due)), name + "heat")
    return own.any(1)
