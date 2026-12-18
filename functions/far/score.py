# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far the far function is from Maverick in float32 on long texts, with PyTorch's bf16 beside it.

    python3 -m functions.far.score text OUT CHECKPOINT                    131,072 tokens of this repository
    python3 -m functions.far.score ids OUT IDS [tokens]                   or lines "0 prompt ; reply ; seed"; short ones go on with the next, which doesn't count
    python3 -m functions.far.score function OUT BENCH LENGTH [layers]     the prover's own pass, on filled weights (frame.py) with their settings
    python3 -m functions.far.score plain OUT CHECKPOINT LENGTHS [layers]  such as 16384,131072. It also looks at each layer's attention.
    python3 -m functions.far.score compare OUT CHECKPOINT LENGTH

The tokens are cut into requests of this length. Every fourth place counts.
"""

import json
import math
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

import numpy as np
import torch
from torch.nn.functional import scaled_dot_product_attention

from own import fresh
from functions.exact.gadgets import EXP
from functions.exact.rules import settings
from functions.exact.score import WIDTH, logits, mlp, norm, times
from functions.far.format import *
from functions.far.frame import Filler
from functions.far.rules import LENGTHS, WIDE, Far

LEAST, FLOOR, LIFT_ZERO = (getattr(Codes({}), name) for name in ("least", "floor", "lift_zero"))
TOKENS, CHUNK, START, SAMPLES = 2**17, 8192, 200_000, 32


def text(checkpoint):
    from tokenizers import Tokenizer

    root = Path(__file__).resolve().parents[2]
    words = "".join(
        path.read_text()
        for pattern in ("*.md", "spec/*.md", "functions/*/*.md", "plan/*.md", "plan/*.py")
        for path in sorted(root.glob(pattern))
    )
    np.array(
        Tokenizer.from_file(f"{checkpoint}/tokenizer.json").encode(words, add_special_tokens=False).ids[:TOKENS], "<u4"
    ).tofile(out / "tokens")


def ids(path, TOKENS=TOKENS):
    texts = [[int(word) for part in line.split(";")[:2] for word in part.split()] for line in open(path)]
    TOKENS = int(TOKENS)
    np.greater.outer([*map(len, texts)], np.arange(TOKENS // len(texts))).tofile(out / "counts")
    np.array([sum((texts * 2)[i:], [])[: TOKENS // len(texts)] for i in range(len(texts))], "<u4").tofile(
        out / "tokens"
    )


def requests(length):
    x = torch.tensor(np.fromfile(out / "tokens", "<i4")).long().view(-1, length)
    x[:, 0] = START
    return x


def function(bench, length, layers=WIDE["layers"]):
    c = WIDE | settings(json.load(open(f"{bench}/settings")))
    f = Far(c | {"length": int(length), "safeguard": None, "g": LENGTHS[int(length)][0]}, plan=False)
    F, ends, _ = f.F, f.ends(), f.all_words()
    x = f.start(ends)
    for layer in range(int(layers)):
        f.prefix = f"layer{layer}/"
        x = f.layer(x, *f.weights(layer))
    stream = F.buffer("stream", "int", (f.T, f.D), digits="bf16")
    F.program.copy(stream.reshape(i=stream.size), x.array.reshape(i=stream.size))
    F.call("await", {}, {}, {"out": stream})
    F.program.write(program := out / "program")
    (out / "requests").write_text(
        "".join(
            json.dumps({"seed": "00" * 32, "temperature": 0, "prompt": x[:-1], "reply": x[-1:]}) + "\n"
            for x in requests(int(length))[: f.chunks.size // f.parts].tolist()
        )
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
            "16",
            "--no-wait",
            "--dump",
            str(len(open(program).readlines())),
        ],
        check=True,
    )
    [dump] = out.glob("dump.*.stream*")
    stream = (
        torch.from_numpy(np.fromfile(dump, np.int16)).view(torch.bfloat16).view(f.chunks.size, CHUNK, -1)[..., :WIDTH]
    )
    torch.save(stream[np.argsort(f.chunks.ravel())].flatten(0, 1)[3::4].clone(), open(out / f"function{length}", "wb"))
    dump.unlink()


def projected(x, w, about, turns, length, scale=1):
    """q, k and v on (span of attention, head, position, coordinate), in float32."""
    position = torch.arange(len(x), device=x.device) % length
    q, k, v = (times(x, w(f"self_attn.{name}_proj")).unflatten(-1, (-1, HEAD)) for name in "qkv")
    if turns:
        turn = torch.exp(1j * position[:, None, None] * torch.tensor(about["frequencies"], device=x.device)).to(
            torch.complex64
        )
        q, k = ((a.float().view(turn.dtype) * turn).view(torch.float32) for a in (q, k))
    else:
        q = q * (1 + 0.1 * torch.log1p(((position + 1) // CHUNK).float()))[:, None, None]
    return [a.float().unflatten(0, (-1, CHUNK if turns else length)).transpose(1, 2) for a in (q * scale, k, v)]


def attention(x, w, *more):
    q, k, v = (a.to(x.dtype) for a in projected(x, w, *more))
    o = [
        scaled_dot_product_attention(
            q[:, 5 * i : 5 * i + 5], *(a[:, i : i + 1].expand(-1, 5, -1, -1) for a in (k, v)), is_causal=True
        )
        for i in range(k.shape[1])
    ]
    return times(torch.cat(o, 1).transpose(1, 2).flatten(2).flatten(0, 1), w("self_attn.o_proj"))


def look(x, w, about, turns, length):
    """How near rows come to a refusal, as shares of each limit, and how much o errs on some late rows."""
    q, k, v = (
        a.bfloat16() for a in projected(x, w, about, turns, length, math.log2(math.e) / math.sqrt(HEAD) / 2**SCORE_UNIT)
    )
    g, n, span = LENGTHS[length][0], q.shape[2], torch.arange(q.shape[2], device=x.device)
    exponent = {side: a.view(torch.int16) >> 7 & 255 for side, a in (("q", q), ("k", k))}
    lift = (
        exponent["k"].amax((2, 3)).view(-1, length // n, 8).amax(1, True).expand(-1, length // n, -1).flatten(0, 1)
        - 126
    ).clamp(-LIFT_ZERO)[..., None, None]
    rank = {
        "q": exponent["q"] - 127 + LEAST["q"] + lift.repeat_interleave(5, 1),
        "k": exponent["k"] - 127 + LEAST["k"] - lift,
    }
    square = {
        side: (4.0 ** (rank[side] - FLOOR[side]).clamp(0) * ((a.view(torch.int16) >> 4 & 7) + 9.0) ** 2)
        .double()
        .sum(-1)
        for side, a in (("q", q), ("k", k))
    }
    longest = (
        square["k"]
        .amax(2)
        .view(-1, length // n, 8)
        .amax(1, True)
        .expand(-1, length // n, -1)
        .flatten(0, 1)
        .repeat_interleave(5, 1)
    )
    bound = (square["q"] * longest[..., None] / 2**SQUARE_UNIT).sqrt() / 8
    true = q.float().norm(dim=-1) * k.float().norm(dim=-1).amax(2).repeat_interleave(5, 1)[..., None] / 8

    r, low, later = torch.empty_like(bound), torch.empty_like(bound), torch.zeros(2, device=x.device)
    m = min(2048, 2**28 // n)
    for a, b, i in ((a, b, i) for a in range(len(q)) for b in range(8) for i in range(0, n, m)):
        S = (
            torch.bmm(q[a, 5 * b : 5 * b + 5, i : i + m], k[a, b, : i + m].T.expand(5, -1, -1), out_dtype=torch.float32)
            / 8
        )
        masked, own = span[i : i + m] > span[i : i + m, None], S[..., i:].clone()
        S[..., i:].masked_fill_(masked, math.inf)
        low[a, 5 * b : 5 * b + 5, i : i + m] = S.amin(-1)
        S[..., i:].masked_fill_(masked, -math.inf)
        top = r[a, 5 * b : 5 * b + 5, i : i + m] = ((S * math.log(2)).logsumexp(-1) / math.log(2) / STEP).ceil()
        y = (STEP * top[..., None] - own)[:, masked & (span[i : i + m] // g == span[i : i + m, None] // g)]
        later = torch.maximum(later, torch.stack([-y.min(), y.max()]))
    cells, offset = LABELS[0] / 2**CELL, OFFSET >> CELL
    found = dict(
        reach=((STEP * r.abs() + bound) / (STEP * REACH)).max(),
        loose=(bound / true.clamp(1))[true > 64].mean(),
        rank=rank["q"].max(),
        size_r=r.abs().max(),
        y=(STEP * r - low).max() / cells,
        over=later[0] / offset,
        under=later[1] / (cells - offset),
    )

    rows, errors, rest = n - 1 - torch.arange(SAMPLES, device=x.device) * 61, [], 0
    curve, hub = (
        torch.tensor(a, device=x.device).double() for a in (CURVE, [EXP.numbers(0, 2 * c)["size"] for c in range(256)])
    )
    for b, row in ((b, row) for b in range(8) for row in rows.tolist()):
        keys, values = (a[-1, b, : row + 1].double() for a in (k, v))
        products = q[-1, 5 * b : 5 * b + 5, row, None].double() * keys
        S, (c, s) = products.sum(-1) / 8, (
            (products.abs() * 2.0 ** (bits + SCORE_UNIT) + 0.5).floor().copysign(products).sum(-1)
            for bits in (CELL, FINE)
        )
        rest = max(rest, (s - WIDE_CELL * c).abs().max().item())
        y = ((r[-1, 5 * b : 5 * b + 5, row, None] * (STEP << FINE) - s) / WIDE_CELL).floor().long()
        z = (((S.amax(-1, True) / 8).ceil() * 8 - S) * 256).long()
        exact = torch.exp2(S - S.amax(-1, True))
        weights = [
            exact,
            curve[y % 256] * torch.exp2(-(y // 256).double()) * (y < DEAD),
            hub[z % 256] * torch.exp2(-(z // 256).double()) * (z < 144 * 256),
        ]
        o, *others = [P @ values / P.sum(-1, True) for P in weights] + [
            exact.bfloat16().double() @ values / exact.sum(-1, True)
        ]
        errors.append(torch.stack([(a - o).square().sum(-1) / o.square().sum(-1) for a in others]))
    far, hub, flash = torch.cat(errors, 1).mean(1).sqrt()
    return found | dict(rest=rest, far=far, hub=hub, flash=flash)


def plain(checkpoint, lengths, layers=48):
    filler, pool, lengths = Filler(WIDE, checkpoint, out), ThreadPoolExecutor(8), [*map(int, lengths.split(","))]
    read, about = filler.read, filler.about
    streams = [
        (n, read("model.embed_tokens.weight").cuda()[requests(n).cuda().flatten()].to(kind))
        for n in lengths
        for kind in (torch.float32, torch.bfloat16)
    ]
    for layer in range(int(layers)):
        w, routed, turns = (
            cache(lambda name: read(f"model.layers.{layer}.{name}.weight").cuda().t()),
            [],
            about["rotary"][layer],
        )
        for length, stream in streams:
            n = norm(stream, w("input_layernorm"))
            if stream.dtype == torch.float32:
                print(
                    length,
                    layer,
                    "near" if turns else "far",
                    *(f"{key} {float(x):.4g}" for key, x in look(n, w, about, turns, length).items()),
                    flush=True,
                )
            stream += attention(n, w, about, turns, length)
            routed.append((stream, n, torch.zeros(len(n), dtype=torch.long, device=n.device)))
            for x, n, choice in zip(*(a.split(2**14) for a in routed[-1])):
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
                (x, n, at) for x, n, choice in routed for at in (choice == e).nonzero()[:, 0].split(2**14)
            ):
                share = times(n := n[at], w("feed_forward.router"))[:, e, None].sigmoid()
                shared = mlp(n, *(w(f"feed_forward.shared_expert.{name}_proj") for name in ("gate", "up", "down")))
                x[at] += shared + mlp(share * n, *both.chunk(2, 1), down)
        print("layer", layer, time.strftime("%X"), flush=True)
    for i, length in enumerate(lengths):
        torch.save([x[3::4].cpu() for _, x in streams[2 * i : 2 * i + 2]], open(out / f"plain{length}", "wb"))


def compare(checkpoint, length):
    gain, head = (Filler(WIDE, checkpoint, out).read(name + ".weight").cuda().t() for name in ("model.norm", "lm_head"))
    head, figures = head.double(), []
    for true, rough, own in zip(
        *(
            x.cuda().split(1024)
            for x in (
                *torch.load(out / f"plain{length}", weights_only=True),
                torch.load(out / f"function{length}", weights_only=True),
            )
        )
    ):
        true, rough = (norm(x, gain).double() @ head for x in (true, rough))
        true, logs = true.log_softmax(1), torch.stack([logits(own, gain, head), rough]).log_softmax(2)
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
    figures, position = torch.cat(figures, 2), torch.arange(3, max(TOKENS, int(length)), 4, device="cuda") % int(length)
    if (out / "counts").exists():
        counts = torch.from_numpy(np.fromfile(out / "counts", bool)[3::4]).cuda()
        figures, position = figures[..., counts], position[counts]
    print("The largest gap between a token's two probabilities, by position:")
    for first, end in [
        (0, int(length)),
        *((a, b) for a, b in ((0, 2**13), (2**13, 2**15), (2**15, 2**17)) if a < int(length)),
    ]:
        own = figures[..., (first <= position) & (position < end)]
        runs = own[:, 0].split(256, 1)
        draws = torch.stack(
            [
                torch.cat([runs[i] for i in draw], 1).quantile(0.995, 1)
                for draw in np.random.default_rng(0).choice(len(runs), (1000, len(runs)))
            ]
        ).T
        for kind, (gap, divergence, other), ratios in zip(("function", "bf16"), own, (draws / draws[1]).sort()[0]):
            print(
                f"{first} to {end}, {gap.numel()} places, {kind}: 99.5th percentile {gap.quantile(0.995):.4f} ({ratios[25]:.2f} to {ratios[-25]:.2f} of bf16's), mean {gap.mean():.5f},",
                f"worst {gap.max():.3f}; KL {divergence.mean():.2e}; another best token at {other.mean():.2%}",
            )


if __name__ == "__main__":
    torch.backends.cuda.matmul.allow_tf32 = True
    out = fresh(Path(sys.argv[2]))
    {f.__name__: f for f in (text, ids, function, plain, compare)}[sys.argv[1]](*sys.argv[3:])
