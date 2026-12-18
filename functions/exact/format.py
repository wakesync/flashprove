# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's numbers (FUNCTION.md). A number is a multiple of 2^grid, and under 2^top in size."""

from decimal import Context, Decimal, localcontext
from functools import cache

from functions.exact.gadgets import CURVES, EXP, GATE, POINT, SIGN, STORE, Entry, power

HEAD, LONGEST, EXPERTS = 128, 8192, 256
GRID, TOP = -133, 128  # of bf16 numbers
NORM_BITS, NORM_GRID = 14, -148  # of a norm's factor r. The length of x r is at most 2^7.
NORMED_GRID, NORMED_TOP = 3 * GRID + NORM_GRID, 2 * TOP + 14  # of a sum of x r gain w
MEAN_GRID = -38  # of a query's factor
WEIGHT_GRID, SILU_GRID = (min(x & -x for x in cell.E1 if x).bit_length() - 1 - POINT for cell in (EXP, GATE))
SILU_TOP, TURN_TOP = 132, 4
SCORE_UNIT = -3  # A score is q.k / 8 octaves.
LIFT = NORMED_TOP + 1  # A dense layer adds this power of two to its router's best logit.
REFERENCE = 260  # A query's word is an eighth of its reference, plus this power of two.
BLOCK = 4096

SITES = {
    "turned": Entry(STORE, NORMED_GRID + GRID, NORMED_TOP + TURN_TOP + 1, 3),
    "value": Entry(STORE, NORMED_GRID, NORMED_TOP, 2),
    "score": Entry(EXP, 2 * GRID + SCORE_UNIT, 2 * TOP + 9 + SCORE_UNIT, 2),
    "mixed": Entry(STORE, MEAN_GRID + WEIGHT_GRID + GRID, TOP, 3),
    "stream": Entry(STORE, 2 * GRID, 2 * TOP + 15, 2),
    "long_stream": Entry(STORE, 2 * GRID, 2 * TOP + 15, 3),
    "gate": Entry(GATE, NORMED_GRID, NORMED_TOP, 2),
    "neuron": Entry(STORE, NORMED_GRID + SILU_GRID, NORMED_TOP + SILU_TOP, 3),
    "routed_gate": Entry(GATE, NORMED_GRID + GRID, NORMED_TOP, 3),
    "routed_neuron": Entry(STORE, NORMED_GRID + GRID + SILU_GRID, NORMED_TOP + SILU_TOP, 3),
    "margin": Entry(SIGN, NORMED_GRID, NORMED_TOP + 2, 3),
    "sums": Entry(SIGN, NORMED_GRID + GRID, NORMED_TOP, 3),  # These have either sign, and are never laid.
    "bare_sums": Entry(
        SIGN, NORMED_GRID + GRID, NORMED_TOP, 2
    ),  # The GPU keeps each token's factor apart. Drawn, they are sums.
}

# Row words: numbers that aren't negative, each in so many u32, the lowest first. CALLS.md says what they hold.
WORDS = {
    "norm": {
        "mantissa": 1,
        "spare": 1,
        "step": 7,
        "costep": 7,
        "factor": 8,
        "low": 15,
        "high": 15,
        "total": 18,
        "under": 18,
        "over": 18,
    },
    "query": {"factor": 2, "under": 6, "over": 6, "reference": 9, "others": 1},
    "route": {"best": 26, "under": 26, "over": 26, "share": 14, "step": 36, "sigmoid": 8, "first": 8, "ties": 8},
}


def turns_of(frame):
    """The positions that the weights serve. Only small frames, for tests, stop at their own."""
    return frame.get("turns") or (LONGEST if frame["positions"] >= 1024 else frame["positions"])


def alone(frame):
    """By layer, the neurons of a place without experts, or 0."""
    usual = [2 * frame["neurons"] * (not (frame.get("everywhere") or i % 2)) for i in range(frame["layers"])]
    return frame.get("alone") or usual


def weights(c):
    """The numbers of each layer's weights, with lines in whole places of 1,024."""
    d, (wide, n) = c["width"], (-(-c[key] // 1024) * 1024 for key in ("width", "neurons"))
    of = {"*": 2 * HEAD * (c["heads"] + c["sources"]) * wide + 4 * HEAD * LONGEST}
    if "pool" in c:
        of["M"] = wide * (3 * 64 * c["scan_heads"] + 256 * c["groups"])
        of["E"] = wide * (2 * (c["latent"] + c["shared"]) + c["pool"]) + c["pool"] * c["picked"] * (c["latent"] + max(c["latent"], 1024))
    routed = 3 * n * wide + c["experts"] * (2 * d * n + (c["neurons"] + 1) * wide)
    kinds = c.get("kinds") or [[*of, "G"]] * c["layers"]
    return [sum((of | {"G": 3 * x * wide or routed})[y] for y in own) for x, own in zip(alone(c), kinds)]


KNOWN_SITES = dict(SITES)  # and those that other functions add


def entry(site):
    return KNOWN_SITES[site.removesuffix("/second")].second if site.endswith("/second") else KNOWN_SITES[site]


def square_words(site):
    """Of a block's sum of phi (1 - phi). The last word is its whole part."""
    e = entry(site)
    return next(n for n in (36, 80) if 32 * (n - 1) + 2 * (e.grid + e.first) >= 0)


def cell_bytes(n):
    return 3 * n


def distance_bytes(site, n):
    return (4 * entry(site).words + 1 + (entry(site).last > 255)) * n


def grid_bytes(site, blocks):
    return (784 * entry(site).words + 32) * blocks


def value_of(code):
    """A bf16 number, in units of 2^GRID."""
    exponent, mantissa = code >> 7 & 255, code & 127
    return (1 - (code >> 15) * 2) * (128 + mantissa << exponent - 1 if exponent else mantissa)


def code_of(value):
    shift = max(abs(value).bit_length() - 8, 0)
    return (value < 0) << 15 | (shift << 7) + (abs(value) >> shift)


def nearest(S):
    """From units of 2^-POINT to those of 2^GRID."""
    key, n = STORE.code(S)
    return STORE.numbers(key, n)["size"] << 4 * key >> 1


@cache
def sigmoid_steps():
    """RN(sigmoid(RN(t))) as pairs: the least t of a step, and its value. Both count 2^GRID. The first step has no end below."""
    points, steps = sorted({0, *(sign * value_of(code) for code in range(0x3B00, 0x4300) for sign in (1, -1))}), [
        (-1 << LIFT - GRID, 0)
    ]
    with localcontext(Context(prec=60)):
        for before, t in zip(points, points[1:]):
            if (value := nearest(int(power(0) / (1 + (Decimal(-t) / 2**-GRID).exp())))) > steps[-1][1]:
                steps.append(((before + t) // 2, value))
    return steps


def config(sites=SITES):
    """What the calls read of all this."""

    def about(e):
        return {
            "cell": type(e.cell).__name__.lower(),
            **{key: getattr(e, key) for key in ("grid", "first", "last", "high", "words", "width")},
        }

    return {
        "sites": {
            name + end: about(entry(name + end)) for name in sites for end in ("", "/second") if entry(name + end)
        },
        "curves": CURVES,
        "sigmoid": [[least >> -GRID - 20, code_of(value)] for least, value in sigmoid_steps()[1:]],
    }
