# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The size of a program's proofs. It varies with the positions, whose paths share some siblings.
A position that is drawn twice is written once, which this count ignores. See spec/MACHINE.md, section 5.

    python3 -m plan.size PROGRAM
"""

import json
import sys
from collections import Counter
from functools import cache
from math import lgamma, log, sqrt
from typing import NamedTuple

import numpy as np

from plan.program import ceil_div, log2

LIMIT, LUCK = 25_000_000, 128
LONG_LIMITS = {
    2**12: 25_000_000,
    2**14: 42_000_000,
    2**15: 43_000_000,
    2**16: 46_000_000,
    2**17: 49_000_000,
    2**18: 75_000_000,
}  # by the length of a long request
WHOLE_LIMITS = LONG_LIMITS | {2**18: 105_000_000}  # if every key is weighed alike


def limit(header):
    """The most bytes that a proof of this program may take."""
    config = header["config"]
    return (WHOLE_LIMITS if "warm_from" in config else LONG_LIMITS).get(
        (
            config.get("length")
            if "chain" in config and "length" in config
            else config.get("spread") and config.get("dealt", header["cards"]) * config.get("positions", 0)
        ),
        LIMIT,
    )


class Size(NamedTuple):
    mean: int
    most: int  # but for a chance of 2^-LUCK
    limit: int

    def __str__(self):
        verdict = "OVER THE LIMIT" if self.most > self.limit else "within the limit"
        return f"size: {self.mean:,} bytes, and at most {self.most:,} but for a chance of 2^-{LUCK}; {verdict}"


@cache
def moment(n, used, t, theta):
    """The logarithm of the mean of exp(theta x siblings)."""
    k = np.arange(t + 1)

    @cache
    def subtree(n, own):
        """Entry k is the same with k positions under this node, times their chance to fall there, over k!."""
        if n == 1 or not own:
            a = k * log(1 / used) - [lgamma(i + 1) for i in k] if own else np.full(t + 1, -np.inf)
        else:
            left, right = subtree(n // 2, min(own, n // 2)), subtree(n // 2, max(own - n // 2, 0))
            a = np.logaddexp.reduce(np.where(k <= k[:, None], left + right[k[:, None] - k], -np.inf), 1)
        a[0] = theta * bool(own)  # With no position under it, a node is one sibling.
        return a

    return subtree(n, used)[t] + lgamma(t + 1)


@cache
def cell_moment(n, cell, t, theta):
    """The same for a binary root, whose positions lie in different cells."""

    @cache
    def subtree(cells):
        """Entry k adds up exp(theta x siblings) over the sets of k of these cells, and is a logarithm."""
        if cells == 1:
            return np.array([theta, 0])
        half, a = 2 ** (log2(cells) - 1), np.full(cells + 1, -np.inf)
        for k, right in enumerate(subtree(cells - half)):
            a[k : k + half + 1] = np.logaddexp(a[k : k + half + 1], subtree(half) + right)
        a[0] = theta
        return a

    m = n // cell
    return subtree(m)[t] - lgamma(m + 1) + lgamma(t + 1) + lgamma(m - t + 1) + theta * t * (log2(cell) + 1)


def fold_moment(n, cell, trees, t, theta):
    """The same for folded trees, which share their positions."""
    return cell_moment(n, cell, t, theta * trees) - theta * trees * t


def messages(line, buffers, cards):
    """The elements in each message of a sum-check (spec/MACHINE.md, section 6)."""
    if line["op"] != "sumcheck":
        return [1] + [2 + line.get("along", 0)] * (5 + log2(cards // line.get("sides", 1)))
    k, degree, masked = line["rounds"], line.get("degree", 1), 0
    for summand in line["summands"]:
        counts, last, linear = Counter(), 0, sum(x["pow"] for x in summand["in"] if x["secret"]) == 1
        for x in summand["in"]:
            has = [d["at"] + b for d, s in zip(summand["dims"], x["s"]) if s for b in range(log2(d["n"]))]
            has += range(k - log2(cards), k) if x.get("c") or buffers[x["b"]].get("each") else []
            counts.update(has * x["pow"])
            masked += (hidden := x["secret"] and not linear)
            last += x["pow"] * (2 if hidden and "maskw" in line else k - 1 in has)
        counts[k - 1] = last + (counts[k - 1] == 0)
        degree = max([degree, *(n for a, n in counts.items() if a < k - ("last" in line))])
    return (
        [1] * ("maskw" in line)
        + [line.get("steep", degree) if a < 5 else degree for a in range(k - 1)]
        + [line.get("last", degree)]
        + [masked] * bool(masked)
    )


def size(path):
    return size_of(*map(json.loads, open(path)))


def size_of(header, *lines):
    cards, buffers, draws = header["cards"], {}, Counter()
    total = 66
    for line in lines:
        op, senders = line["op"], 1 if line.get("woven") else cards
        if op == "buf":
            buffers[line["name"]] = line
        elif op in ("work", "turns", "sumcheck", "lanes"):
            fill = line.get("fill")
            sizes = (
                [0]
                if op == "work"
                else [fill] * line["n"] if op == "turns" else line.get("fills") or messages(line, buffers, cards)
            )
            total += sum(
                ceil_div(n, fill) * (16 * fill + 8) if fill else 16 * n + 8 * (line.get("bits") != 0) for n in sizes
            )
        elif op == "send":
            total += 16 * line["n"] * (cards if buffers[line["in"]["b"]].get("each") else 1)
        elif op == "commit":
            total += 32 + 16 * line.get("points", 2) * senders * sum(part["rows"] for part in line["parts"])
        elif op == "open":
            total += (16 * senders * line["rows"] + 32 * ("salt" in line and "more" not in line)) * line["t"]
            draws[moment, line["n"], line.get("used", line["n"]), line["t"]] += "more" not in line
        elif op in ("bitcommit", "bitfold"):
            total += 32 + 64 * 16 * line["points"] if op == "bitcommit" else 53 * 16 + 3 * 8
        elif op == "bitend":
            total += 24 + (26 * 16 + 8) * line["blocks"]
        elif op == "bitopen":
            total += 512 * line["t"] + 8
            draws[cell_moment, line["n"], line["cell"], line["t"]] += 1
        elif op == "foldcommit":
            total += 32 + 7 * 16
        elif op == "foldopen":
            total += 128 * line["t"] * len(line["trees"])
            draws[fold_moment, line["n"], line["cell"], len(line["trees"]), line["t"]] += 1
        elif op == "tie":  # with the index and the seal
            total += 96 + 16 * line.get("points", 2) + (32 + 32 * line.get("points", 2)) * cards * line["total"]

    def siblings(theta, bits):
        """Chernoff's bound, which holds for any theta. Near 0 and with no bits it is the mean."""
        return (sum(count * f(*draw, theta) for (f, *draw), count in draws.items()) + bits * log(2)) / theta

    theta = sqrt(LUCK / (1 + sum(t for *_, t in draws.elements())))
    return Size(total + round(32 * siblings(1e-6, 0)), total + 32 * int(siblings(theta, LUCK)), limit(header))


if __name__ == "__main__":
    print(size(sys.argv[1]))
