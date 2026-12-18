# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hybrid function's calls in Python (CALLS.md), for the CPU prover."""

from functions.exact import model
from functions.exact.model import RAW_BF16, entry, floats, get, product, put, routed_product, whole
from functions.hybrid import experts_model, format, scan_model  # format makes the sites known


def update(part, bufs, c, grid):
    if part == "scan_":
        return scan_model.scan_update(bufs, c) << format.NORMED_GRID - grid
    x = (
        floats(bufs[part + "in"]) if part + "in" in bufs else get(bufs, part).values() * floats(bufs[part + "lift"])[0]
    ).reshape(bufs["out"].size // c["width"], -1)
    if part == "routed_":
        return routed_product(x, floats(bufs[part + "weights"], x.shape[1], c["width"]), bufs["choice"], grid)
    return product(x, floats(bufs[part + "weights"], x.shape[1]).T, grid)


def hybrid_add(args, bufs, c):
    grid = entry(args["site"]).grid
    put(
        bufs,
        "",
        args["site"],
        sum((update(part, bufs, c, grid) for part in args["parts"]), whole(floats(bufs["stream"], c["width"]), grid)),
    )


def call(name, args, bufs, config):
    own = {"experts": vars(experts_model), "scan": vars(scan_model), "hybrid": globals()}.get(name.split("_")[0])
    return own[name](args, bufs, config) if own else model.call(name, args, bufs, config)
