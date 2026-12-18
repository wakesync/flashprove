# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What is taken beside rounded_scores, within ../exact/takes.py."""

from functions.exact.format import alone
from functions.exact.takes import frame, framed, within
from functions.far.record import LENGTHS
from statement import spec
from statement.limits import offered

SIZES = dict(
    layers=("layers: a depth", 1, 2, 51),
    width=("d_model", 256, 256, 6144),
    heads=("Attention.heads", 8, 8, 48),
    sources=("Attention.kv_heads", 1, 1, 16),
    neurons=("MoE.expert.hidden, or half of MLP.hidden beside MoE,", 128, 128, 9216),
)
ALONE, NEAR, FAR = 18432, 2040, 480  # the last two: a member's heads in all layers, and in the causal ones


def unserved(near, far):
    if near > NEAR or far > FAR:
        return f"Attention.heads: beside rounded_scores the GPU prover takes up to {NEAR} in all layers and {FAR} in causal ones, in eights a layer, not {near} and {far}"


def written(m):
    """The least member is served."""
    yield spec.nodes(m.fields, "chunked"), "softmax: rounded_scores stands beside chunked masks"
    heads = -(-max(spec.span(m, spec.get(x, "heads"))[0] for x in spec.nodes(m.fields, "Attention")) // 8) * 8
    stacks = ([x[2]] * m.bounds[x[1]][0] if x[0] == "times" else x[1] for x in spec.options(spec.get(m.fields, "layers")))
    least = min(stacks, key=len)
    yield not (why := unserved(heads * len(least), heads * sum(not spec.nodes(x, "chunked") for x in least))), why


def refusals(model):
    c = frame(model)
    yield from within(c, SIZES, beside := "beside rounded_scores")
    yield max(alone(c)) <= ALONE, offered("MLP.hidden", max(alone(c)), f"up to {ALONE}", beside)
    yield from framed(c)
    for _, n, *_ in model.get("rooms", ()):
        yield n in LENGTHS, offered("Key.length", n, LENGTHS, beside)
