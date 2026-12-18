# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Converts a smaller Llama 4 so that it fits a frame (frame.py).

    python3 -m functions.ints.pad MODEL FRAME OUT

Spare channels are zero. Heads, neurons and experts are repeated, and the copies share their output. Spare layers come
last; they repeat the first two, and their output matrices are zero. In real arithmetic none of this changes the model.
"""

import functools
import json
import sys
from dataclasses import replace
from pathlib import Path

import torch
from torch.nn.functional import pad

from functions.ints import convert, frame
from functions.ints.settings import HEAD


def repeated(x, dim, n, shared=False):
    index = torch.arange(n, device=x.device) % x.shape[dim]
    x = x.movedim(dim, -1)[..., index]
    return (x / index.bincount()[index] if shared else x).movedim(-1, dim)


class Padded(convert.Release):
    def __init__(self, folder, shape, layers):
        self.small = small = convert.Release(folder)
        self.copies = max(small.shape["queries"] // shape["queries"], 1)  # of a key head, which share its queries
        self.keys = small.shape["key_heads"] * self.copies
        assert small.layers <= layers and all(
            small.shape[key] <= n * (self.copies if key == "queries" else 1) for key, n in shape.items()
        ), "the model is larger than the frame"
        self.folder = small.folder
        self.config, self.shape, self.layers = small.config, shape, layers
        self.ratio = small.shape["width"] / shape["width"]
        self.eps = small.eps * self.ratio

    def source(self, i):
        return i if i < self.small.layers else i % 2

    def rotary(self, i):
        return self.small.rotary(i) if i < self.small.layers else i % 4 != 3

    def moments(self, site, x):
        if site != "o":
            return pad(x, (0, self.shape["width"] - self.small.shape["width"]) * x.dim())
        rows = torch.arange(len(x), device=x.device).view(self.keys, -1, HEAD)
        rows = repeated(repeated(rows, 0, self.shape["key_heads"]), 1, self.shape["queries"]).flatten()
        return x[rows][:, rows]

    def wide(self, x):
        return pad(x.float(), (0, self.shape["width"] - x.shape[-1]))

    def reading(self, x):
        """A norm's output grows with the spare channels."""
        return self.wide(x).double() * self.ratio**0.5

    def get(self, name):
        return (self.reading if name == "model.norm.weight" else self.wide)(self.small.get(name))

    def attention(self, i):
        def heads(x, queries, shared=False):
            x = x.view(self.keys, -1, HEAD, x.shape[1])
            return (
                repeated(repeated(x, 0, self.shape["key_heads"], shared), 1, queries, shared).flatten(0, 2).contiguous()
            )

        (*qkv, o), n = self.small.attention(self.source(i)), self.shape["queries"]
        qkv[1:] = (x.unflatten(0, (-1, HEAD)).repeat_interleave(self.copies, 0).flatten(0, 1) for x in qkv[1:])
        return (
            *(heads(self.reading(x), count) for x, count in zip(qkv, (n, 1, 1))),
            heads(self.wide(o.T.contiguous()).double(), n, True).T,
        )

    def gain(self, i):
        return self.reading(self.small.gain(self.source(i)))

    def router(self, i):
        router = self.small.router(self.source(i))
        return None if router is None else repeated(self.reading(router), 0, self.shape["experts"]).contiguous()

    def halves(self, i):
        plain, *routed = self.small.halves(self.source(i))
        n = self.shape["neurons" if routed else "dense"]

        def neurons(gate, up, down):
            return (
                repeated(self.wide(gate), 0, n),
                repeated(self.wide(up), 0, n),
                repeated(self.wide(down.T), 0, n, True).contiguous().T,
            )

        experts = [neurons(*e) for half in routed for e in half]
        return [[neurons(*plain[0])]] + [
            [experts[e % len(half)] for e in range(self.shape["experts"])] for half in routed
        ]

    @functools.cached_property
    def first_token(self):
        return [self.reading(self.small.first_token[self.source(i)]) / self.ratio for i in range(self.layers)]


class Converter(convert.Converter):
    def layer(self, i):
        layer, weights = super().layer(i)
        for key in {"o", "down", "routed_down"} & weights.keys() if i >= self.release.small.layers else ():
            weights[key].zero_()
        return layer, weights


def main(model, name, out):
    public, model, out = frame.listed(name), Path(model), Path(out)
    recipe = replace(convert.RECIPES["twelve"], head_unit=public["unit"])
    convert.main([str(model), str(out)], Converter(Padded(model, public["shape"], len(public["layers"])), recipe))
    frame.fill(json.loads((out / "settings.json").read_text()), public, out)


if __name__ == "__main__":
    main(*sys.argv[1:])
