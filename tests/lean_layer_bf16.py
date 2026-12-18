# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's eval against the reference on one layer in bf16, at the widths of Maverick (with 16 experts) or Nemotron, on made-up weights.

    python3 tests/lean_layer_bf16.py short|long|nemotron TOKENS KLE    7 GB of disk under out/
"""

import sys
from multiprocessing import active_children
from pathlib import Path
from tempfile import TemporaryDirectory
from time import time

import numpy as np

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
from reference import lean, member

draw, (kind, n, program) = np.random.default_rng(0), sys.argv[1:]


def w(*shape, spread=0.02, at=0):
    some = (at + draw.normal(0, spread, min(np.prod(shape), 2**24 + 1))).astype("f4").view("u4") >> 16
    return np.resize(some.astype("u2"), shape)


norm = lambda d, eps=944473272714526720: dict(eps=eps, dim="width", W=dict(gain=w(d, spread=0.1, at=1)))
mlp = lambda d, h, *e, keys="gate up": dict(hidden=h, W={x: w(*e, h, d) for x in keys.split()} | dict(down=w(*e, d, h)))
if kind == "nemotron":
    d, sizes = 4096, dict(x=1024, b=128, c=128)
    W = {x: w(8, y, d) for x, y in (sizes | dict(z=1024, step=16)).items()} | dict(rate=w(8, 16, 4, spread=0.2, at=1), out=w(d, 8, 1024))
    W |= {x + y: w(8, m, *k, spread=0.3) for x, m in sizes.items() for y, k in (("_taps", [4]), ("_bias", []))} | {x: w(8, 16, spread=1) for x in ("step_bias", "skip")}
    first = {"is": "Mamba2"} | dict(heads=128, groups=8, head_dim=64, norm=norm(8192, 2**57), W=W)
    W = dict(router=w(512, d), bias=w(512, 4), latent_in=w(1024, d), latent_out=w(d, 1024)) | {x + "_gain": w(d, spread=0.1, at=1) for x in ("latent", "shared")}
    second = dict(experts=512, top_k=22, router="sigmoid_lut", latent=1024, gain=5 << 64, shared_gain=1 << 64, W=W)
    second |= dict(expert=mlp(1024, 2688, 512, keys="up"), shared=mlp(d, 5376, keys="up"))
else:
    d, rope = 5120, {"is": "RoPE"} | dict(theta="5e5", scaling="none", period=8192)
    W = dict(q=w(40, 128, d), k=w(8, 128, d), v=w(8, 128, d), o=w(d, 40, 128))
    first = {"is": "Attention"} | dict(heads=40, kv_heads=8, pos=rope, temperature="none", mask=dict(length=8192), kv_map="grouped", W=W)
    second = dict(experts=16, router="sigmoid", normalize="none", expert=mlp(d, 8192, 16), shared=mlp(d, 8192), W=dict(router=w(16, d)))
m = {"is": "bf16"} | dict(vocab=4096, used_tokens=4096, d_model=d, start_token="any", depth=1, norm=norm(d), W=dict(embedding=w(4096, d, spread=1), head=w(4096, d)))
m |= dict(context=131072, softmax="rounded_scores") if kind == "long" else dict(context=8191, softmax="exact_scores")
m["layers"] = [[x | dict(pre_norm=norm(d)) for x in (first, {"is": "MoE"} | second)]]
due = member.run(m, tokens := draw.integers(4096, size=int(n)).tolist())
(ROOT / "out").mkdir(exist_ok=True)
with TemporaryDirectory(dir=ROOT / "out") as folder:
    lean.laid(folder, m)
    began = time()
    taps, logits, _ = lean.passed(program, folder, tokens)
equal = all((a == b.exact).all() for a, b in zip(taps, due.taps, strict=True)) and (logits == due.logits(range(len(tokens)))).all()
print(kind, n, f"tokens, {time() - began:.0f} s:", "equal" if equal else "differ")
[x.terminate() for x in active_children()]
sys.exit(not equal)
