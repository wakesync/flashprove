# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far the function is from Maverick in float32, with PyTorch's bf16 beside it.

    python3 -m functions.exact.score function OUT ROWS FOLDER [layers]    the prover's own calls, on a folder of frame.py
    python3 -m functions.exact.score plain OUT ROWS CHECKPOINT [layers]
    python3 -m functions.exact.score compare OUT ROWS CHECKPOINT

ROWS has rows.u32, texts of 1,024 tokens, and mask.u8, which marks the places that count. The first two steps leave last streams.
The function's last norm and head are taken in float64 here.
"""

import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

import numpy as np
import torch
from torch.nn.functional import scaled_dot_product_attention, silu

from own import fresh
from functions.ends.gumbel import UNIT
from functions.exact.format import NORM_BITS
from functions.exact.frame import Filler
from functions.exact.rules import WIDE, Exact

WIDTH, EPSILON, SLOTS, CARDS = 5120, 1e-5, 12, 8


def function(bench, layers=WIDE["layers"]):
    f = Exact(WIDE | {"slots": SLOTS, "safeguard": None}, plan=False)
    F, ends, _ = f.F, f.ends(), f.all_words()
    x = f.start(ends)
    for layer in range(int(layers)):
        f.prefix = f"layer{layer}/"
        x = f.layer(x, *f.weights(layer))
    F.program.copy(F.stored("stream", x, x.axes, "bf16").array, x.array)
    F.call("await", {}, {}, {"out": F.stores[-1]})
    F.program.write(program := out / "program")
    streams = []
    for batch in tokens.view(-1, SLOTS * CARDS, 1024).tolist():
        (out / "requests").write_text(
            "".join(json.dumps({"seed": "00" * 32, "temperature": 0, "prompt": x, "reply": [0]}) + "\n" for x in batch)
        )
        subprocess.run(
            [
                "build/prove",
                program,
                out / "dump",
                "--weights",
                bench,
                "--requests",
                out / "requests",
                "--padding",
                "skip",
                "--heap",
                "24",
                "--dump",
                str(len(open(program).readlines())),
            ],
            check=True,
        )
        [dump] = out.glob("dump.*.stream*")
        streams += (
            torch.from_numpy(np.fromfile(dump, np.int16))
            .view(torch.bfloat16)
            .view(CARDS, SLOTS, 1024, -1)[..., :WIDTH]
            .unbind(1)
        )
        dump.unlink()
    torch.save(torch.cat(streams), open(out / "function", "wb"))


def times(x, w):
    """The weights are bf16, so two TF32 products keep 22 bits of a float32."""
    if x.dtype == w.dtype:
        return x @ w
    high, w = (x.view(torch.int32) + 4096 & -8192).view(x.dtype), w.float()
    return high @ w + (x - high) @ w


def norm(x, gain):
    return (x * (x.float().square().mean(-1, True) + EPSILON).rsqrt()).to(x.dtype) * gain


def mlp(x, gate, up, down):
    return times(silu(times(x, gate)) * times(x, up), down)


def attention(x, w, turns):
    qkv = [times(x, w(f"self_attn.{name}_proj")).unflatten(-1, (-1, 128)).transpose(1, 2) for name in "qkv"]
    for i in range(2 * turns):
        turn = torch.exp(1j * torch.arange(1024)[:, None] * 5e5 ** (-torch.arange(64).double() / 64)).to(
            x.device, torch.complex64
        )
        qkv[i] = (qkv[i].float().view(turn.dtype) * turn).view(torch.float32).to(x.dtype)
    o = scaled_dot_product_attention(*(a.repeat_interleave(40 // a.shape[1], 1) for a in qkv), is_causal=True)
    return times(o.transpose(1, 2).flatten(2), w("self_attn.o_proj"))


def plain(checkpoint, layers=48):
    read, pool = Filler(WIDE, checkpoint, out).read, ThreadPoolExecutor(8)
    streams = [read("model.embed_tokens.weight").cuda()[tokens].to(kind) for kind in (torch.float32, torch.bfloat16)]
    for layer in range(int(layers)):
        w, routed = cache(lambda name: read(f"model.layers.{layer}.{name}.weight").cuda().t()), []
        for stream in streams:
            routed.append((stream, torch.empty_like(stream), tokens.cuda()))
            for x, n, choice in zip(*(a.split(8) for a in routed[-1])):
                x += attention(norm(x, w("input_layernorm")), w, layer % 4 < 3)
                n[:] = norm(x, w("post_attention_layernorm"))
                if layer % 2:
                    choice[:] = times(n, w("feed_forward.router")).argmax(-1)
                else:
                    x += mlp(n, *(w(f"feed_forward.{name}_proj") for name in ("gate", "up", "down")))
        experts = zip(
            *(
                read(f"model.layers.{layer}.feed_forward.experts.{name}_proj")
                for name in ("gate_up", "down")
                if layer % 2
            )
        )
        for e, (both, down) in enumerate(pool.map(lambda pair: [a.pin_memory().cuda() for a in pair], experts)):
            for x, n, at in (
                (x, n, (*at.T,)) for x, n, choice in routed for at in (choice == e).nonzero().split(2**14)
            ):
                share = times(n := n[at], w("feed_forward.router"))[:, e, None].sigmoid()
                shared = mlp(n, *(w(f"feed_forward.shared_expert.{name}_proj") for name in ("gate", "up", "down")))
                x[at] += shared + mlp(share * n, *both.chunk(2, 1), down)
        print("layer", layer, time.strftime("%X"), flush=True)
    torch.save([x[mask].cpu() for x in streams], open(out / "plain", "wb"))


def logits(x, gain, head):
    mantissa, exponent = (x.double().square().mean(-1, True) + EPSILON).rsqrt().frexp()
    return (x * (mantissa * 2**NORM_BITS).floor().ldexp(exponent - NORM_BITS) * gain @ head * 2**UNIT).ceil() / 2**UNIT


def compare(checkpoint):
    gain, head = (Filler(WIDE, checkpoint, out).read(name + ".weight").cuda().t() for name in ("model.norm", "lm_head"))
    head, figures = head.double(), []
    for true, rough, own in zip(
        *(
            x.cuda().split(1024)
            for x in (
                *torch.load(out / "plain", weights_only=True),
                torch.load(out / "function", weights_only=True)[mask],
            )
        )
    ):
        true, rough = (norm(x, gain).double() @ head for x in (true, rough))
        true, logs = true.log_softmax(1), torch.stack([logits(own, gain, head), rough, rough.bfloat16()]).log_softmax(2)
        figures.append(
            torch.stack(
                [
                    (logs.exp() - true.exp()).abs().amax(2),
                    (true.exp() * (true - logs)).sum(2),
                    logs.argmax(2) != true.argmax(1),
                ],
                1,
            )
        )
    figures = torch.cat(figures, 2)
    texts = figures[:, 0].split(mask.sum(1).tolist(), 1)
    draws = torch.stack(
        [
            torch.cat([texts[i] for i in draw], 1).quantile(0.995, 1)
            for draw in np.random.default_rng(0).choice(len(texts), (1000, len(texts)))
        ]
    ).T
    print(f"{mask.sum()} places. The largest gap between a token's two probabilities:")
    for kind, (gap, divergence, other), ratios in zip(
        ("function", "bf16", "bf16, logits too"), figures, (draws / draws[1]).sort()[0]
    ):
        print(
            f"{kind}: 99.5th percentile {gap.quantile(0.995):.4f} ({ratios[25]:.2f} to {ratios[-25]:.2f} of bf16's), mean {gap.mean():.5f},"
            f" worst {gap.max():.3f};",
            f"KL {divergence.mean():.2e}; another best token at {other.mean():.2%}",
        )


if __name__ == "__main__":
    torch.backends.cuda.matmul.allow_tf32 = True
    out = fresh(Path(sys.argv[2]))
    tokens = torch.tensor(np.fromfile(Path(sys.argv[3], "rows.u32"), "<i4")).long().view(-1, 1024)
    mask = torch.tensor(np.fromfile(Path(sys.argv[3], "mask.u8"), bool)).view_as(tokens)
    {f.__name__: f for f in (function, plain, compare)}[sys.argv[1]](*sys.argv[4:])
