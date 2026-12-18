# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a made-up member has beyond ../exact/drawn.py."""

from functions.exact.drawn import draw
from functions.hybrid.experts_frame import made_up_experts
from functions.hybrid.scan_frame import made_up_scan
from statement.floats import sort_of
from statement.values import get


def further(m, c, d, layers, shapes, config):
    if m.of["M"]:
        own, words = made_up_scan(d, c["scan_heads"], c["groups"])
        shapes["M"] = {"mixer." + key: x for key, x in own.items()}
        config |= words | dict(layer_norm_epsilon=1e-5)
    if m.of["E"]:
        picks = [m.size(get(x, "top_k")) if sort_of(x) == "E" else 0 for _, x in layers]
        pool, *hidden = (m.size(*m.all("E", *path)) for path in (["experts"], ["expert", "hidden"], ["shared", "hidden"]))
        own, words = made_up_experts(d, max(pool, *picks), 0, c["latent"], *hidden)
        shapes["E"] = {"latent.mixer." + key: x for key, x in own.items()} | {"latent.norm.weight": (d,)}
        config |= words | dict(picks_by_layer=picks, gain_bits_by_layer=[[1, 1]] * len(picks))
    config["blocks_by_layer"] = ["".join(map(sort_of, x)) for x in layers]
