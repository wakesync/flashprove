# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's eval against the reference on two layers with all blocks of int_hybrid, at Nemotron 3 Super's sizes and on made-up weights.

    python3 tests/lean_layer_hybrid.py KLE DIR TOKENS EXPERTS VOCAB      512 experts and 131072 tokens take 22 GB in DIR
"""

import re
import sys
from pathlib import Path
from time import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
from lean_eval import differs
from reference import lean, member
from reference.opening import Opening
from statement import spec

program, out, n, E, V = sys.argv[1], Path(sys.argv[2]), *map(int, sys.argv[3:])
D, H, L, N, S, draw = 4096, 128, 1024, 2688, 5376, np.random.default_rng(1)
mamba = dict(x=(64 * H * 3 * D, 1, 26), bc=(2048 * 3 * D, 1, 26), z=(64 * H * 3 * D, 1, 26), step=(H * 3 * D, 1, 26), x_taps=(256 * H, 2, 7000), bc_taps=(8192, 2, 7000))
mamba |= dict(x_bias=(64 * H, 3, 2**20), bc_bias=(2048, 3, 2**20), step_scale=(H, 1, 31), step_bias=(H, 3, 2**20), rate=(H, 3, 2**20), floor=(H, 1, 9, 0), skip=(H, 3, 32000), z_scale=(64 * H, 1, 64))
moe = dict(router=(E * D, 2, 3000), router_scale=(E, 1, 100), bonus=(E, 3, 2**18), expert_scale=(E, 2, 640), latent=(L * D, 2, 280), routed_out=(D * L, 2, 400), grade=(E * N, 1, 7))
moe |= dict(up=(E * N * 3 * L, 1, 12), down=(E * 5 * L // 4 * N, 1, 60), shared_up=(S * 3 * D, 1, 26), shared_down=(D * S, 2, 50), shared_down_scale=(D, 2, 40), wide_out=(D * 64 * H, 3, 11000))
heads = dict(q=(4096 * 3 * D, 1, 26), k=(256 * D, 2, 8000), v=(256 * D, 2, 8000), o=(D * 4096, 2, 500), out=(D * 64 * H, 2, 290))
ends = lambda *keys: {x + "_keep": (8, 2, 20, 20) for x in keys} | {x + "_least": (8, 3, 1000, 0) for x in keys}
files = {"embedding/lines": (V * D, 3, 2**20), "head/lines": (V * 3 * D, 2, 200), "head/unused": (V, 1, 0)}
for i, own in enumerate((moe | ends("wide_out", "shared_down"), heads | ends("out", "o"))):
    files |= {f"layer{i}/super/{key}": x for key, x in (mamba | own).items()}
for name, (count, digits, most, *least) in files.items():
    (path := out / "weights" / name).parent.mkdir(parents=True, exist_ok=True)
    x = draw.integers(*least or [-most], most + 1, count, dtype=np.int8 if digits == 1 else np.int32)
    with open(path, "wb") as file:
        [(x + 256**k // 255 * 128 >> 8 * k).astype(np.int8).tofile(file) for k in range(digits)]
on = dict(member0=8, group=8, query0=4, key_head=2, pick=22) | {"start/super/family": 1}
on |= {f"layer{i}/super/{x}": int(x in live) for i, live in enumerate(("layer wide three_bytes", "layer narrow attention")) for x in "layer wide narrow attention three_bytes".split()}
words = {"mask/" + x: [1] * k for x, k in on.items()} | {"model/gain": 64, "model/super/start_epsilon": 2**51, "model/super/group_epsilon": 2**25}
text = re.sub(r"(vocab = )\d+", rf"\g<1>{V}", (ROOT / "tests/full/hidden.model").read_text())
m = member.member(spec.read(text.replace("private d_expert <= 8192 step 256", f"d_expert = {N}")), Opening(out / "weights", words))
due, began = member.run(m, tokens := draw.integers(V, size=n).tolist()), lean.laid(out, m) and time()
taps, logits, flags = lean.passed(program, out, tokens)
found = [y for i, x in enumerate(zip(taps, due.taps)) for y in differs(f"tap {i}", *x)] + differs("logits", logits, due.logits(np.arange(n))) + differs("saturation", flags, due.capped)
print(f"{n} tokens, {due.capped.sum()} capped, {time() - began:.0f} s:", "; ".join(found) or "equal")
sys.exit(bool(found))
