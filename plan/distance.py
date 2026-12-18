# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Bounds the chance that a check matrix has a light code word, by spec/MATRIX.md, part II.

Arrays of bounds hold natural logarithms. Any grids give a valid bound; finer ones a smaller one.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import ceil, comb, inf, log, log2

import numpy as np
from scipy.special import bdtrc, gammaln, logsumexp

EXACT = 12  # up to this weight a series' coefficient is computed, and above it bounded
CROWD = 37  # cubes with at least this many places of a word share one bound
BUSY = 256  # so do blocks with at least this many live first sums

LOG_X = log(2) * np.array([0, 1, 1.5, 2, 2.5, 3, 3.5, 4, 5, 6, 7, 8, 8.5, 9, 9.25, 9.5, 9.75, 10, 10.25, 10.5])
LOG_Y = np.arange(-24, 0, 0.04)
LOG_XI = np.arange(-16, 3, 0.003)
ETA = np.r_[2.0 ** np.array([-60, -20, -14, -10, -8]), np.geomspace(2**-7, 1, 44)]
CUTS = np.array([0, 1e-9, 0.1, 0.25, 0.5, 0.8, 1.2, 1.7, 2.3, 3])  # ranges of n / s that share their x
FIRST = len(LOG_X)  # stands for the x before the first dealing
LEVELS = np.array(list(combinations_with_replacement(range(FIRST), 3))).T
DROP = np.exp(-LOG_X)[:, None, None]

np.seterr(divide="ignore")


def log_comb(n, k):
    return gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)


def step(f, stay, least, most, fatal=0):
    """One random equation, on an array [x, any, r]. It vanishes with a chance from least to most."""
    drop = DROP * np.roll(f, 1, 2)
    drop[..., 0] = 0
    return np.maximum(*(a * stay * f + (1 - a - fatal) * drop for a in (least, most)))


def cube_walk(k, size):
    """G of a cube that holds size places of the word, as [x, eta, r]."""
    r, eta = np.arange(size + 1), ETA[:, None]
    most = np.minimum(0.5**r, comb(size, size // 2) / 2**size)
    empty = 0.5**size if size < CROWD else 0
    half = lambda f: step(f, 1 - eta, empty, most, size * empty)
    signs = lambda f: step(f, 1 - eta, 0, most * ((r < size) | (size == CROWD)))
    f, total = np.ones((FIRST, len(ETA), 1)) * (r > 0), 0
    for i in range(k):
        both = signs(signs(f))
        if i == k - 1 and size <= 4:
            both = (size == 4) * 3 * (3 / 8) ** k * 2.0 ** (r - 4) * DROP ** (r - 1) * (r > 0)
        total = total + comb(k - 1, i) * eta ** (k - 1 - i) * (eta**2 * f + 2 * eta * half(f) + both)
        f = half(f)
    return np.log(total)


@lru_cache(3)
def cube_series(k):
    """P's first coefficients as [x, x', eta, size] and its values as [x, x', eta, y]."""
    rise = np.r_[LOG_X - LOG_X[:, None], [LOG_X]]
    w = np.zeros((FIRST + 1, FIRST, len(ETA), CROWD + 1))
    for size in range(1, CROWD + 1):
        by_rank = cube_walk(k, size) + rise[..., None, None] * np.arange(size + 1)
        w[..., size] = np.r_[by_rank[:FIRST].max(3), by_rank[FIRST:, ..., size]]
    count = lambda size: size * k * log(2) - gammaln(size + 1)
    few, many = np.arange(CROWD), np.arange(CROWD, max(CROWD, 2**k) + 1)
    head = w[..., :CROWD] + count(few)
    values = np.full(w.shape[:3] + LOG_Y.shape, inf)
    for at in zip(*np.nonzero(rise >= 0)):
        tail = logsumexp(count(many) + LOG_Y[:, None] * many + rise[at] * (many - CROWD), 1)
        values[at] = np.logaddexp(logsumexp(head[at][:, None] + LOG_Y[:, None] * few, 2), w[at][:, CROWD:] + tail)
    return head, values


def coefficients(slots, k, apart, weights):
    """[y^s] P^M for each s of the weights, with one y for all, as [x, x', eta, s]."""
    (head, values), cubes = cube_series(k), slots >> k
    if min(weights) < max(weights) or max(weights) > min(EXACT, cubes):
        best = (cubes * values - np.mean(weights) * LOG_Y).argmin(3)[..., None]
        return cubes * np.take_along_axis(values, best, 3) - LOG_Y[best] * weights
    power, most = [head[..., 0]], 3 if apart and weights[0] < 8 else EXACT
    for n in range(1, weights[0] + 1):
        power.append(
            logsumexp(
                [log((cubes + 1) * i / n - 1) + head[..., i] + power[n - i] for i in range(1, min(n, most) + 1)], 0
            )
        )
    return np.stack([power[s] for s in weights], 3)


@lru_cache(4)
def both_sides(slots, k, apart, corners):
    return [coefficients(slots, k, apart, weights) for weights in zip(*corners)]


@lru_cache(None)
def block_weights(span, outputs):
    """b, not its logarithm, as [x, live first sums]."""
    law = np.bincount(np.arange(2**16) % span) / 2**16
    spectrum = abs(np.fft.fft(law, 2**13)) ** 2
    rho = np.array([np.mean(spectrum ** (live // 2)) for live in range(BUSY + 1)])
    r = np.arange(outputs + 2)
    f = np.ones((FIRST, BUSY + 1, 1)) * (r > 0)
    for _ in range(outputs):
        f = step(f, 1, 0, np.minimum(rho[:, None], law.max() ** r))
    return f.max(2)


@lru_cache(8)
def mix_series(blocks, block, span, outputs):
    """(1 + Q)^B - 1 as [x, xi]."""
    b, live = block_weights(span, outputs), np.arange(1, min(block + 1, BUSY))
    scale = block * np.logaddexp(0, LOG_XI)
    q = b[:, live] @ np.exp(log_comb(block, live)[:, None] + live[:, None] * LOG_XI - scale)
    if block >= BUSY:
        q += b[:, BUSY:] * bdtrc(BUSY - 1, block, 1 / (1 + np.exp(-LOG_XI)))
    power = blocks * np.logaddexp(0, np.log(q) + scale)
    return power + np.log(-np.expm1(-power))


@lru_cache(6)
def dealing_bound(slots, k, apart, block, span, outputs, corners):
    """A dealing's factor, summed over each range of n, as [x, x', last x, corner, range]."""
    blocks = ceil((k + 1) * (slots >> k) / block)
    end = min((k + 1) * max(map(sum, corners)), blocks * block) + 1
    edges = np.unique(np.r_[0, np.geomspace(1, end, ceil(100 * log(end))).round()])
    n, last = edges[:-1], edges[1:] - 1  # the runs

    heavy, light = both_sides(slots, k, apart, corners)
    shared = np.searchsorted(ETA[:-1], ETA + (1 - ETA) * last[:, None] / (blocks * block))
    eta = (heavy.mean(3)[:, :, None] + light.mean(3)[:, :, shared] - last[:, None] * np.log(ETA)).argmin(3)[..., None]
    light = np.take_along_axis(light, shared[np.arange(len(n))[:, None], eta], 2)
    cube = (np.take_along_axis(heavy, eta, 2) + light - last[:, None] * np.log(ETA)[eta]).swapaxes(2, 3).copy()

    starts = np.unique(np.searchsorted(n[:-1], CUTS * max(map(sum, corners))))
    factors = []
    for series in mix_series(blocks, block, span, outputs):
        xi = np.searchsorted(np.diff(series) / np.diff(LOG_XI), n)
        mix = np.minimum(0, series[xi] - n * LOG_XI[xi] - log_comb(blocks * block, n)) * (n > 0)
        factors.append(np.maximum.reduceat(cube + mix, starts, 3) + np.log(np.diff([*starts, len(n)])))
    return np.stack(factors, 2)


def word_bits(matrix, *corners):
    """-log2 of the chance of a word with given weights on the two sides, anywhere between these corners. Only the hashed check sums count."""
    weights, (x0, x1, x2) = np.array(corners), LEVELS
    divisor = LOG_X[x2, None] + 2 * log_comb(matrix.slots, weights).sum(1)

    def ranges(apart=None):
        factors = [
            dealing_bound(matrix.slots, k, j == apart, block, matrix.range, matrix.hashed, corners)
            for j, (k, block) in enumerate(matrix.dealings)
        ]
        bound = inf
        for order in permutations(range(3)):
            a, b, c = (factors[j] for j in order)
            a, b, c = a[FIRST, x0, x2] - divisor[..., None], b[x0, x1, x2], c[x1, x2, x2]
            product = a[..., :, None, None] + b[..., None, :, None] + c[..., None, None, :]
            bound = np.minimum(bound, product.max(1).min(0).transpose(np.argsort(order)))
        return bound

    bound = ranges()
    if ((0 < weights) & (weights < 8)).all(0).any():
        for j in range(3):
            np.moveaxis(bound, j, 0)[:, 0, 0] = np.moveaxis(ranges(j), j, 0)[:, 0, 0]
        bound[0, 0, 0] = -inf  # such a try doesn't pass
    return -(logsumexp(bound) + log(matrix.sides) + 0.01) / log(2)  # 0.01 covers equal keys, further tries and rounding


def failure_bits(matrix, weight):
    """-log2 of the chance of a word of at most this weight. A box spans weights s, of which u lie on the lighter side."""
    chance, boxes = 0, [(1, weight, 0, weight * (matrix.sides - 1))]
    while boxes:
        s0, s1, u0, u1 = boxes.pop()
        s0, u1 = max(s0, 2 * u0), min(u1, s1 // 2)
        if u0 > u1:
            continue
        volume, corners = (s1 - s0 + 1) * (u1 - u0 + 1), {(s - u, u) for s in (s0, s1) for u in (u0, u1)}
        bits = word_bits(matrix, *corners) - log2(volume) if s1 < 2 * s0 else 0
        if volume == 1 and bits < 100:
            return 0
        if volume == 1 or bits > 145:
            chance += 2.0**-bits
        elif s1 >= 2 * s0 or (s1 - s0) ** 2 * u1 >= (u1 - u0) ** 2 * s1:
            boxes += [(s0, (s0 + s1) // 2, u0, u1), ((s0 + s1) // 2 + 1, s1, u0, u1)]
        else:
            boxes += [(s0, s1, u0, (u0 + u1) // 2), (s0, s1, (u0 + u1) // 2 + 1, u1)]
    return -log2(chance)
