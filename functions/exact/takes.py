# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The frames and keys in bf16 that planner, cards and Lean's programs take (spec/TAKEN.md)."""

from itertools import takewhile
from math import log1p

from functions.exact.format import HEAD, LONGEST, alone, weights
from statement.limits import keys, offered
from statement.turns import FINE, frequencies

SIZES = dict(  # the field, its step, least and most
    layers=("layers: a depth", 1, 2, 96),
    width=("d_model", 256, 256, 16128),
    heads=("Attention.heads", 4, 4, 252),
    neurons=("MoE.expert.hidden, or half of MLP.hidden beside MoE,", 128, 128, 16256),
    experts=("MoE.experts", 8, 8, 256),
)
ALONE, LAYER, ENDS, ROWS = 24576, 26_095_796_224, 14336 << 18, 2**16
ROOMY, ROOM = 70e9, 88e9  # bytes on a card; past the first a key is fitted, and buffers may wait on the host (run/long/fit.py)


def within(c, sizes, beside="in bf16"):
    for key, (field, step, least, most) in sizes.items():
        yield c[key] % step == 0 and least <= c[key] <= most, offered(field, c[key], f"{least} to {most}, step {step}", beside)


def frame(model):
    return {"everywhere": True} | model["shape"]


def framed(c):
    d, heads, sources, n, lines = *(c[key] for key in ("width", "heads", "sources", "neurons")), c["ends"]["lines"]
    yield from within(c, SIZES)
    yield lines in [2**k for k in range(15, 19)], offered("vocab", lines, "a power of two from 32768 to 262144", "in bf16")
    yield heads * sources % 8 == 0 and heads + 2 * sources <= 384, offered(
        "Attention.kv_heads", sources, "heads x kv_heads a multiple of 8, and heads + 2 kv_heads up to 384", f"beside heads = {heads}"
    )
    yield c["experts"] % 32 or 256 % c["experts"] == 0, offered("MoE.experts", c["experts"], "all but 96, 160, 192 and 224", "in bf16")
    yield lines * d <= ENDS, offered("d_model", d, f"up to {ENDS // lines}", f"beside vocab = {lines}")
    yield c["layers"] <= 51 or "sees" not in c, offered("layers: a depth", c["layers"], "up to 51", "beside chunked")
    yield sources > 1 or "sees" not in c, offered("Attention.kv_heads", sources, "2 or more", "beside chunked")
    for x in {*alone(c)}:
        yield x % 128 == 0 and x <= ALONE, offered("MLP.hidden", x, f"up to {ALONE}, step 128", "in bf16")
    yield sum(weights(c)) <= 51 * LAYER, offered("layers: a depth", c["layers"], f"up to {51 * LAYER} weights in all layers", "beside these sizes")
    if 0 in alone(c):
        most = next((x for x in range(2**18 // max(n, d) * 8, 0, -8) if max(weights(c | {"experts": x})) <= LAYER), 0)
        yield c["experts"] <= most, offered("MoE.experts", c["experts"], f"up to {most}", f"beside hidden = {n} and d_model = {d}")


def halves(c, rows):
    """For each kind of second block, its bytes in so many rows and its weights on a card."""
    return [(92 * rows * (x or 2 * c["neurons"]), 3 * c["width"] * (x or c["neurons"] * (1 + c["experts"] // 8))) for x in {*alone(c)}]


def need(c, slots, n, mixers=(), others=()):
    """Bytes on a card for the largest member, read off loads of many shapes: in a layer, and in the head."""
    rows, d, lines, q, k = slots * n, c["width"], c["ends"]["lines"], HEAD * c["heads"], HEAD * c["sources"]
    late = n > 7 * 1024  # Such keys fetch weights later, and lend the scores' room.
    scores = rows * (n + 32) // 2 * c["heads"] * (25.5 if late else 30.5)
    most = lambda blocks: (max(x for x, _ in blocks), max(w for _, w in blocks))
    (first, w), (second, more) = most([(rows * (100 * q + 91 * k) + scores, 2 * d * (q + k)), *mixers]), most([*halves(c, rows), *others])
    at_once = max((7 << 28) // lines // n, 1)
    turn = min(slots, -(-(own := slots + at_once // 4) // -(-own // at_once))) * n
    return max(
        7.7e9 + rows * (108_000 + 101 * d) + first + second + (2.25 if late else 4.2) * (w + more) + 1.7 * lines * d,
        28.8e9 + rows * (14 * d + 93 * q + 83 * k) + second / 16 + (2.5 if late else 0.2) * (w + more) + lines * (14.8 * turn + 1.7 * rows + 2.6 * d),
    )


def tabled(fixes, n):
    """The tables differ, and keep their range."""
    for x in fixes.get("query_factor", []):
        yield x["offset"] <= LONGEST, offered("log_position.offset", x["offset"], f"up to {LONGEST}")
        first, last = (1 + x["slope"] * log1p((t + x["offset"]) // x["step"]) for t in (0, n - 1))
        yield first + 2**-12 <= last <= 3.9, "log_position.scale: within the context the factor grows by 2^-12 or more, and stays within 3.9"
    for x in (x["scaling"] for x in fixes.get("rotary", []) if "scaling" in x):  # Lean has 20 digits of pi.
        yield x["original_context"] <= 2**14 * (x["high_frequency"] - x["low_frequency"]), "llama3: original_context is at most 2^14 (high_freq_factor - low_freq_factor)"
    if (own := [*map(frequencies, fixes.get("rotary", []))])[1:]:
        yield n * max(abs(a - b) for a, b in zip(*own)) >> FINE - 12, "pos: the two values of RoPE turn alike, within 2^-12 at the context's end"


def refusals(model, need=need):
    c, turns = frame(model), model["turns"]
    yield from framed(c)
    yield from tabled(model.get("fixes", {}), turns)
    yield turns % 1024 == 0 and turns <= LONGEST, offered("context", turns, f"1024 to {LONGEST}, step 1024", "beside exact_scores")
    yield turns > 1024 or "rooms" not in model, "Key.name: named keys aren't offered beside context = 1024"
    for slots, n, shared in keys(model) * ("rooms" in model or "slots" in model):
        least = 2048 + 256 * shared
        yield n == 1024 or n >= least and n % 256 == 0, offered("Key.length", n, f"1024, or from {least} on, step 256", "in bf16")
        yield slots * n % 512 == 0 or c["heads"] % 8 == 0 or "sees" not in c, offered("Key.slots", 8 * slots, "a multiple of 16", f"beside chunked, length = {n} and heads off 8")
        most = sum(1 for _ in takewhile(lambda x: need(c, x, n) <= ROOM, range(1, ROWS // n + 1)))
        yield slots <= most, offered("Key.slots", 8 * slots, f"up to {8 * most}, for the cards' memory", f"beside length = {n} and these sizes")
