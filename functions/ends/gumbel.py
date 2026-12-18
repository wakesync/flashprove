# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The table of Gumbel noise, in exact integer steps.

The steps are FlashProve 0.16.0's (docs/model.md, section 12; Apache-2.0), which aim to match vLLM's sampler on Triton's random numbers.
"""

import hashlib
import struct
from functools import cache

UNIT, NOISE_BITS = 10, 15  # Noise, rounded logits and scores count 2^-UNIT nats.


def round24(y):
    """To 24 significant bits, ties to even."""
    cut = y.bit_length() - 24
    return y if cut <= 0 else (y + (1 << cut - 1) - 1 + (y >> cut & 1)) >> cut << cut


def log2(y):
    """In units of 2^-48."""
    result = y.bit_length() - 1
    w = y << 63 - result
    for _ in range(48):
        w *= w
        bit = w >> 127
        result, w = 2 * result + bit, w >> 63 + bit
    return result


def minus_ln(y, point):
    """-ln(y / 2^point), in units of 2^-48."""
    return 195_103_586_505_167 * ((point << 48) - log2(y)) >> 48


def gumbel(x):
    """-ln(-ln(1 - x / 2^31)) + 5 ln 2, in units of 2^-48."""
    u = max(round24(round24(x) * (2**24 - 1)), 2**24 - 1)
    return minus_ln(u, 60) if u < 2**39 else minus_ln(minus_ln(2**55 - u, 55), 53)


@cache
def table():
    """The noise at each index of ENDS.md section 2."""
    entries = [0] * 2**16
    for side in range(2):
        for e in range(31):
            for m in range(1024):
                low, high = (-(-(k << e) >> 11) for k in (1024 + m, 1025 + m)) if e else (m, 1)
                if low < high:
                    ends = (2**31 - 1 - k if side else k for k in (low, high - 1))
                    entries[side << 15 | e << 10 | m] = sum(map(gumbel, ends)) // 2
    assert hashlib.sha256(struct.pack("<65536Q", *entries)).hexdigest().startswith("090e3da3a772ee5a")
    return [entry >> 48 - UNIT for entry in entries]
