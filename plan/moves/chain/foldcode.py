# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The numbers of a folded code for the kernel."""

import math


def fold_code(n, k, skip):
    """(n, len, agree, D, r and skip) for n leaves and k coefficients, with the least agreement that plan/chain/__init__.py's leaf_bits counts."""

    def enough(D, r):
        m = D // (k - 1)
        return 12 * n * math.comb(r + 5, 6) + 5 * (k - 1) * math.comb(m + 5, 6) < (D + 1) * math.comb(m + 5, 5)

    found = []
    for r in 1, 2, 4, 16, 64, 256:
        low, high = 0, 2**12 * (k - 1) - 1
        if enough(high, r):
            while high - low > 1:
                low, high = (low, (low + high) // 2) if enough((low + high) // 2, r) else ((low + high) // 2, high)
            found.append((high // (12 * r) + 1, high, r))
    agree, D, r = min(found)
    assert agree <= n
    return n, k, agree, D, r + 2**32 * skip
