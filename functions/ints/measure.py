# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Measures the second moments with which convert.py --measured rounds the weights.

    python3 -m functions.ints.measure MODEL OUT [gradients]

The model reads random token numbers, and no text. OUT gets the longest and the median row ahead of each layer and the head, the moments of the matrices' inputs, and if asked of the gradient
at each layer's end. The gradient is that of a sampled token's likelihood and of the routers' close calls.
"""

import sys
from collections import defaultdict
from pathlib import Path

import torch
from torch.nn.functional import cross_entropy, scaled_dot_product_attention, silu

from functions.ints.convert import DEVICE, Release, in_fixed_order
from functions.ints.settings import HEAD

ROUTES = 0.5  # the weight of a close call against that of a token


class Model:
    def __init__(self, folder, out):
        self.release, self.out, self.moments = Release(folder), Path(out), defaultdict(int)
        self.out.mkdir(parents=True, exist_ok=True)

    def note(self, site, x):
        if not x.requires_grad:
            rows = x[:, 1:].flatten(0, 1).float()
            self.moments[site] += rows.T @ rows
        return x.bfloat16()

    def save(self, i):
        while self.moments:
            site, x = self.moments.popitem()
            torch.save((x / x.trace()).cpu(), open(self.out / f"{i}.{site}.pt", "wb"))

    def longest(self, i, xs):
        torch.save(max(x[:, 1:].norm(dim=2).max() for x in xs).cpu(), self.out / f"{i}.longest.pt")
        torch.save(torch.cat([x.norm(dim=2) for x in xs]).median().cpu(), self.out / f"{i}.usual.pt")

    def norm(self, site, x):
        return self.note(site, x / (x.square().mean(-1, keepdim=True) + self.release.eps).sqrt())

    def rotate(self, x):
        speeds = self.release.config["rope_theta"] ** (-torch.arange(0, HEAD, 2, device=DEVICE) / HEAD)
        angle = torch.arange(x.shape[2], device=DEVICE).outer(speeds)
        return (
            torch.view_as_real(torch.view_as_complex(x.float().unflatten(3, (-1, 2))) * (1j * angle).exp())
            .flatten(3)
            .bfloat16()
        )

    def layer(self, i):
        """A function from the stream to the next one and a loss."""
        *qkv, o = (w.bfloat16() for w in self.release.attention(i))
        Release.halves.cache_clear()
        gain, router, halves = self.release.gain(i).bfloat16(), self.release.router(i), self.release.halves(i)
        neurons = lambda x, gate, up, down: (silu(x @ gate.T) * (x @ up.T)) @ down.T

        def run(x):
            n = self.norm("stream", x)
            q, k, v = ((n @ w.T).unflatten(2, (-1, HEAD)).transpose(1, 2) for w in qkv)
            q, k = map(self.rotate, (q, k)) if self.release.rotary(i) else (q, k)
            x = (
                x
                + self.note(
                    "o",
                    scaled_dot_product_attention(q, k, v, is_causal=True, enable_gqa=True).transpose(1, 2).flatten(2),
                )
                @ o.T
            )
            n = self.norm("inner", x).flatten(0, 1)
            y, loss = neurons(n * gain, *halves[0][0]), 0
            if router is not None:
                top, experts = (n.float() @ router.float().T).topk(min(len(router), 2))
                order, margin, share = experts[:, 0].argsort(), top[:, 0] - top[:, -1], top[:, 0].sigmoid()
                queues = (n * gain * share[:, None].bfloat16())[order].split(
                    experts[:, 0].bincount(minlength=len(router)).tolist()
                )
                y = y.index_add(0, order, torch.cat([neurons(rows, *w) for rows, w in zip(queues, halves[1])]))
                close = margin.detach().quantile(0.3).clamp(min=1e-30)
                loss = ROUTES * (margin * torch.randn_like(margin) * share.detach() * (margin < close)).sum() / close
            return x + y.view_as(x), loss

        return run

    def measure(self, tokens, back):
        release, streams = self.release, []
        xs = release.get("model.embed_tokens.weight")[tokens].float().split(4)
        for i in range(release.layers):
            streams.append([x.bfloat16().cpu() for x in xs])
            self.longest(i, xs)
            xs = [x for x, _ in map(self.layer(i), xs)]
            self.save(i)

        self.longest(release.layers, xs)
        head, gradients = release.get("lm_head.weight") * release.get("model.norm.weight"), []
        for x in xs:
            self.norm("stream", x)
        self.save(release.layers)
        for x in xs * back:
            logits = (self.norm("stream", x.requires_grad_()) @ head.T).flatten(0, 1).float()
            gradients += torch.autograd.grad(
                cross_entropy(logits, logits.softmax(1).multinomial(1)[:, 0], reduction="sum"), x
            )
        for i in reversed(range(release.layers * back)):
            gradients = list(self.back(self.layer(i), streams.pop(), gradients))
            self.save(i)

    def back(self, layer, xs, gradients):
        for x, g in zip(xs, gradients):
            length = g.norm(dim=2, keepdim=True)
            self.note(
                "gradient", g * (length.quantile(0.9) / length).clamp(max=1)
            )  # A few tokens would drown the rest.
            y, loss = layer(x := x.to(DEVICE).float().requires_grad_())
            yield from torch.autograd.grad((y * g).sum() + loss, x)


def main(model, out, gradients=False, rows=None, positions=1024):
    in_fixed_order()
    torch.manual_seed(0)
    model = Model(model, out)
    shape = model.release.shape
    rows = rows or 4 * min(-(-max(shape["width"], shape["queries"] * shape["key_heads"] * HEAD) // 320), 16)
    tokens = (
        model.release.config["vocab_size"] ** torch.rand(rows, positions)
    ).long() - 1  # Small numbers are the common tokens.
    tokens[:, 0] = model.release.config["bos_token_id"]
    model.measure(tokens.to(DEVICE), bool(gradients))


if __name__ == "__main__":
    main(*sys.argv[1:])
