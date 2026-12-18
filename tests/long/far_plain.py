# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A plain statement of the far function's attention, against model.py's calls on odd numbers.

python3 tests/long/far_plain.py
"""

import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path[0] = str(Path(__file__).resolve().parents[2])
from functions.exact.format import code_of, nearest, value_of
from functions.exact.frame import pieces
from functions.far import model, total_model

getcontext().prec = 50
M = [int(4096 * Decimal(2) ** (Decimal(-2 * i - 1) / 512) + Decimal("0.5")) for i in range(256)]


def near(x):
    return int(abs(x) + Fraction(1, 2)) * (1 if x >= 0 else -1)


def score(q, k, bits):
    return sum(near(a * b / 8 * 2**bits) for a, b in zip(q, k))


def weight(y):
    return M[y % 256] * Fraction(2) ** (-12 - y // 256) if y < 168 * 256 else 0


def attend(q, keys, values):
    """The reference, and o in units of 2^-133."""
    s = [score(q, k, 15) for k in keys]
    r = -(max(s) // -(2**18))  # Below this a key has y < 0.
    while sum(P := [weight((2**18 * r - x) // 128) for x in s]) > 1:
        r += 1
    factor = Fraction(int(2**24 / sum(P)), 2**24)
    return r, [nearest(int(factor * sum(p * v[i] for p, v in zip(P, values)) * 2**1280)) for i in range(len(q))]


def hole():
    """Cells whose weights add up to exactly 1 down to the last octave but eight, and one more there."""
    left, cells = 2**171, []
    while left >= 2**16:
        cells.append(next(y for y in range(160 * 256) if M[y % 256] << 159 - y // 256 <= left - 2**14))
        left -= M[cells[-1] % 256] << 159 - cells[-1] // 256
    sums = {0: []}
    while left not in sums:
        sums = {x + M[i]: [*used, 159 * 256 + i] for x, used in sums.items() for i in range(256)}
    return cells + sums[left] + [165 * 256]


def main():
    c = {"cards": 2, "slots": 1, "positions": 32, "length": 64, "heads": 4, "sources": 2, "chunks": [1, 0]}
    rng, n = np.random.default_rng(0), 64
    for name, low, high, shift, far in (
        ("usual", -3, 1, 0, 1),
        ("near", -3, 1, 0, 0),
        ("spread", -30, 2.4, 0, 1),
        ("tilted", -8, 2, 90, 1),
        ("tilted back", -8, 2, -80, 1),
        ("tiny", -134, -100, 0, 1),
        ("wild", -134, 127.9, 0, 1),
        ("hole", -3, 1, 0, 1),
    ):
        q, k, v = (
            pieces(rng.choice([-1, 0, 1], shape, p=[0.45, 0.1, 0.45]) * 2 ** (rng.uniform(low, high, shape) + s))[
                ..., 0
            ].reshape(2, -1)
            for shape, s in (((n, 4, 128), shift), ((n, 2, 128), -shift), ((n, 2, 128), 0))
        )
        if name == "hole":
            s = -128 * np.resize(hole() + [200 * 256] * n, n) - 64
            q, k = 0 * q, 0 * k
            q.reshape(n, 4, 128)[..., :3], k.reshape(n, 2, 128)[..., :3] = (
                pieces(8.0)[0],
                pieces(s / 2**15, 3)[np.r_[32:64, :32], None],
            )
        total = name in ("wild", "hole")
        bufs = dict(
            q=q,
            k=k,
            v=v,
            sources=pieces([[0, 1], [1, 0], [0, 1], [0, 0]]).reshape(1, -1),
            far=pieces([far] * 8).reshape(1, -1),
            words=np.zeros((2, 32 * 4 * (24 if total else 16)), np.uint32),
            cells=np.zeros((2, 4), np.uint8),
            out=0 * q,
            picks=np.zeros((1, 4), np.uint32),
            tops=np.zeros((2, 32 * 4 * (9 if total else 1)), np.uint32),
        )
        (total_model if total else model).far_attend({}, bufs, c)
        tops = total_model.long(bufs["tops"].reshape(n, 4, -1)) - 2 ** (257 if total else 16)
        assert name != "hole" or (bufs["words"].reshape(n, 4, 24)[..., 1] == 1).any()
        q, k, v = (
            [
                [[Fraction(value_of(int(w)), 2**133) for w in vector] for vector in token]
                for token in x.reshape(n, -1, 128)
            ]
            for x in (q, k, v)
        )
        for token in range(0, n, 7):
            seen = [j for j in range(n) if j // 32 == token // 32 and j <= token or far and j // 32 > token // 32]
            for head, source in enumerate([1, 0, 1]):
                r, o = attend(q[token][head], [k[j][source] for j in seen], [v[j][source] for j in seen])
                assert (
                    r == tops[token, head]
                    and [*map(code_of, o)] == bufs["out"].reshape(n, 4, 128)[token, head].tolist()
                ), (name, token, head)
        assert not bufs["out"].reshape(n, 4, 128)[:, 3].any()
        print(name, "ok")


if __name__ == "__main__":
    main()
