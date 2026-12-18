# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Layers with some kinds of functions/hybrid alone (spec/MIXED.md, section 1), on made-up weights: a batch, and one-time proofs that must fail for other files.

python3 tests/hybrid_kinds.py [thin] mixed some | gated | public [K/N]
"""

import sys
from pathlib import Path

import numpy as np

sys.path[:0] = [str(Path(__file__).resolve().parent)]
import strict
from functions.exact.frame import pieces

FRAMES = {
    "some": ({}, dict(kinds=["M", "*GE", "M*E"], blocks="M*EME")),
    "gated": ({}, dict(kinds=["ME", "*G", "M*G"], blocks="*G*G")),
    "public": (dict(rotary=[]), dict(kinds=["ME", "M", "*E"], blocks="MEM*E")),
}


def cases(frame, fixes, one_entry, norms):
    bits, sources = lambda *x: {"all/tenants": pieces(x)}, lambda *x: pieces(np.eye(4)[[*x]])
    yield "other groups", {f"layer{1 + (frame == 'public')}/sources": sources(0, 0, 1, 1, 2, 2, 3, 3)}, False
    yield "another epsilon", {norms[-2]: pieces([192, 1e-2], 4)}, False
    yield "the lone scan past the width", one_entry("layer0/rest/scan_out", 256, 256, 192 * 256), False
    yield "tables off the menu", {"layer2/turn_q": pieces(np.tile([1, 0], 64 * 64), 2)}, False
    if frame == "some":
        yield "other bits where one kind stands", bits(1, 0, 0, 0, 0, 1), True
        yield "no bit there", bits(2, 1, 1, 0, 0, 0), False
        yield "the other half's bit", bits(0, 1, 1, 1, 0, 0), False
        yield "the other mixer's bit", bits(0, 1, 1, 0, 1, 0), False
        yield "both halves", one_entry("layer1/mlp/routed_up", 256, 128, 7), False
        yield "both mixers", one_entry("layer2/rest/v", 512, 256, 7), False
        yield "heads awake beside the scan", {"layer2/awake": pieces([1] * 8)}, False
        yield "lone experts past the width", one_entry("layer2/mlp/latent_out", 256, 128, 200 * 128), False
    if frame == "gated":
        yield "a dense layer routes", one_entry("layer1/rest/router", 1, 256, 300), False
        yield "both mixers", one_entry("layer2/rest/scan_z", 128, 256, 7), False
        yield "a muted layer wakes", one_entry("layer0/rest/scan_z", 128, 256, 7), True
        yield "another K in the last layer", {"layer2/sources": sources(0, 1, 2, 3, 0, 1, 2, 3)}, False
    if frame == "public":
        yield "keys that turn", {"layer2/turn_k": pieces(np.tile([0, 1], 64 * 64), 2)}, False


if __name__ == "__main__":
    [frame] = FRAMES.keys() & sys.argv
    strict.main(frame, FRAMES[frame][0], lambda *given: cases(frame, *given), FRAMES[frame][1])
    print("ok")
