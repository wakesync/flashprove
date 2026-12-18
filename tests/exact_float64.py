# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Compares the exact function with Llama 4 in float64, and with the same in PyTorch's bfloat16, on a small model in a larger frame."""

import sys
import tempfile
from pathlib import Path

import numpy as np
import torch

from exact import KINDS, SMALL, write_weights
from functions.exact import model
from functions.exact.frame import Filler
from functions.exact.rules import Exact

OWN = {"layers": 4, "width": 128, "heads": 2, "sources": 1, "neurons": 64, "experts": 2}


def llama(tensor, x):
    def w(name):
        return tensor(f"model.layers.{layer}.{name}").to(x.dtype)

    def norm(name):
        return (x.double() * (x.double().square().mean(-1, True) + 1e-5).rsqrt()).to(x.dtype) * w(name + ".weight")

    def swiglu(n, gate, up, down):
        return (torch.nn.functional.silu(n @ gate) * (n @ up)) @ down

    turn = (1j * torch.arange(x.shape[1])[:, None] * 5e5 ** (torch.arange(64).double() / -64)).exp()
    for layer in range(OWN["layers"]):
        n = norm("input_layernorm")
        q, k, v = ((n @ w(f"self_attn.{name}_proj.weight").T).unflatten(2, (-1, 128)).transpose(1, 2) for name in "qkv")
        if layer % 4 < 3:
            q, k = (
                torch.view_as_real(torch.view_as_complex(a.double().unflatten(3, (64, 2))) * turn)
                .flatten(3)
                .to(x.dtype)
                for a in (q, k)
            )
        o = torch.nn.functional.scaled_dot_product_attention(q, k, v, is_causal=True, enable_gqa=True)
        x = x + o.transpose(1, 2).flatten(2) @ w("self_attn.o_proj.weight").T
        n = norm("post_attention_layernorm")
        update = swiglu(
            n,
            *(
                w(f"feed_forward.{'shared_expert.' * (layer % 2)}{name}_proj.weight").T
                for name in ("gate", "up", "down")
            ),
        )
        if layer % 2:
            top, choice = (n @ w("feed_forward.router.weight").T).max(-1)
            for e, (both, down) in enumerate(
                zip(w("feed_forward.experts.gate_up_proj"), w("feed_forward.experts.down_proj"))
            ):
                update[choice == e] += swiglu((n * top.sigmoid()[..., None])[choice == e], *both.chunk(2, 1), down)
        x = x + update
    return x.double()


def fetched(filler, name):
    if not (p := filler.padding.get(name)):
        return np.fromfile(filler.folder / name, np.uint16)
    data, out, (lines, length) = (
        np.fromfile(filler.folder / p["file"], np.uint8),
        np.zeros((len(p["blocks"]), *p["room"]), np.uint8),
        p["own"],
    )
    for room, block in zip(out, p["blocks"]):
        if block >= 0:
            room[:lines, :length] = data[
                p["at"] + (block * lines + np.c_[:lines]) * (length + p["gap"]) + np.arange(length)
            ]
    return out.view(np.uint16)


def ours(config, filler):
    """The first stream and the last."""

    def buffer(x):
        b = F.arrays({"": x})[""].buffer
        return held.setdefault(
            b,
            np.zeros(
                (config["cards"] if b.each else 1, b.n), {"int": np.uint16, "raw": np.uint8}.get(b.kind, np.uint32)
            ),
        )

    F, held = Exact(config, plan=False).run(), {}
    for line in F.program.lines:
        if line.fields.get("name") == "fetch":
            held[line.writes[0]] = fetched(filler, line.fields["args"]["file"]).reshape(-1, line.writes[0].n)
    first = buffer(F.calls[0][2]["in"])
    first.flat = fetched(filler, f"input{first.size // config['width']}/x")
    for name, args, reads, writes in F.calls:
        if name not in ("exact_lay", "exact_squares"):
            model.call(
                name,
                args,
                bufs := {role: buffer(x) for role, x in (reads | writes).items()},
                F.program.header["config"],
            )
        if name == "exact_add":
            last = bufs["out"]
    return (
        torch.tensor(model.floats(x, config["positions"], config["width"])[..., : OWN["width"]]) for x in (first, last)
    )


with tempfile.TemporaryDirectory() as folder:
    write_weights(
        config := SMALL | {"layers": 5, "width": 256, "model": OWN},
        Path(folder),
        lambda shape: KINDS["usual"](shape) * 0.7,
    )
    (filler := Filler(config, f"{folder}/checkpoint", folder)).fill()
    first, last = ours(config, filler)
    true = llama(filler.read, first)
    errors = [
        ((x - true).norm(dim=-1) / true.norm(dim=-1)).median() for x in (last, llama(filler.read, first.bfloat16()))
    ]
print("The median token is off by %.4f, and in PyTorch's bfloat16 by %.4f." % tuple(errors))
sys.exit(not errors[0] < errors[1])
