# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The lines on noise in spec/semantics/constraints.md give the programs' table."""

from functions.ends.gumbel import table


def rd(y):
    u = 1 << max(y.bit_length() - 24, 0)
    q, r = divmod(y, u)
    return u * (q + (2 * r > u or 2 * r == u and q % 2))


def L(y, p):
    r, w = y.bit_length() - 1, y << 64 - y.bit_length()
    for _ in range(48):
        b = w * w >> 127
        r, w = 2 * r + b, w * w >> 63 + b
    return 195_103_586_505_167 * (2**48 * p - r) >> 48


def g(x):
    q = max(rd(rd(x) * (2**24 - 1)), 2**24 - 1)
    return L(q, 60) if q < 2**39 else L(L(2**55 - q, 55), 53)


for far in 0, 1:
    s = lambda k: 2**31 - 1 - k if far else k
    for k in {(1024 + m << e) >> 11 for e in range(31) for m in range(1024)}:
        u, e = 2 ** max(k.bit_length() - 11, 0), k.bit_length()
        assert k % u == 0 and g(s(k)) + g(s(k + u - 1)) >> 39 == table()[2**15 * far + 2**10 * e + (k << 11 >> e) % 2**10]
print("ok")
