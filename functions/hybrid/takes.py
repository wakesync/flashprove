# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What is taken of Mamba2 and latent experts in bf16, beside ../exact/takes.py."""

from functions.exact import takes
from statement.limits import offered

SIZES = dict(
    heads=("Attention.heads beside Mamba2", 8, 8, 248),
    pool=("MoE.experts", 32, 32, 1024),
    chosen=("MoE.top_k", 1, 1, 32),
    latent=("MoE.latent", 128, 128, 2048),
    picked=("MoE.expert.hidden", 128, 128, 8192),
    shared=("MoE.shared.hidden", 128, 128, 8192),
    scan_heads=("Mamba2.heads", 8, 8, 248),
    groups=("Mamba2.groups", 1, 1, 32),
)


def need(c, slots, n):
    rows, d, (pool, chosen, latent, picked, shared, heads, groups) = slots * n, c["width"], map(c.get, [*SIZES][1:])
    scan = rows * (14_400 * heads + 12_000 * groups), d * (192 * heads + 256 * groups)
    experts = rows * ((25 + 21 * (chosen == 32)) * chosen * picked + 83 * shared + 100 * (latent + pool))
    return 3.5e9 + takes.need(c, slots, n, [scan], [(experts, 2 * d * (latent + shared) + pool // 4 * latent * picked)])


def refusals(model):
    c = takes.frame(model)
    yield from takes.within(c, SIZES)
    heads, groups, n = c["scan_heads"], c["groups"], max(c["picked"], c["latent"])
    yield heads % (2 * groups) == 0 and heads <= 16 * groups, offered("Mamba2.groups", groups, "2 to 16 heads a group, step 2", f"beside heads = {heads}")
    yield c["pool"] * n <= 2**21, offered("MoE.experts", c["pool"], f"up to {2**21 // n // 32 * 32}", f"beside hidden or latent = {n}")
    yield c["layers"] <= 48, offered("layers: a depth", c["layers"], "up to 48", "beside Mamba2 or latent")
    yield c["pool"] % 128 == 0 or c["pool"] <= 64, offered("MoE.experts", c["pool"], "32, 64 and multiples of 128", "with latent")
    yield not model.get("packed"), offered("batching", "shared", "whole", "beside Mamba2 or latent")
    yield from takes.refusals(model, need)
