# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far the function is from the released model in float32, with bf16 beside it.

python3 -m functions.gained.score float32 | bfloat16 CHECKPOINT REQUESTS OUT
python3 -m functions.gained.score function CLASS WEIGHTS REQUESTS OUT     runs the prover's own calls; WEIGHTS is a folder of menu/fill.py
python3 -m functions.gained.score compare CHECKPOINT WEIGHTS REQUESTS OUT
"""

import json
import sys
from pathlib import Path
from types import SimpleNamespace

import torch

from own import fresh
from functions.gained.format import CAP
from functions.gained.released import Released
from functions.menu.classes import UNIT, listed
from functions.menu.rules import Menu
from functions.super.score import numbers, runs


def rows(x, requests):
    """All but the first and last tokens'."""
    return torch.cat([row[1 : len(r["prompt"] + r["reply"]) - 1] for row, r in zip(x, requests)])


def floats(name, checkpoint, requests, out):
    model, requests = Released(checkpoint, "cuda"), list(map(json.loads, open(requests)))
    model.stored = getattr(torch, name)
    for last in model.streams(
        torch.tensor([[model.start, *(r["prompt"] + r["reply"] + [0] * 1024)[1:1024]] for r in requests])
    ):
        pass
    torch.save(rows(model.norm(last, model.last_gain()), requests).cpu(), open(out / name, "wb"))


def function(name, weights, requests, out):
    model = json.loads((weights / "model.json").read_text())
    settings = listed(name) | {"cards": 2, "slots": 8, "layers": len(model["config"]["layers"]), "safeguard": None}
    F = Menu(settings, model, True, plan=False).F
    X = next(a for a in F.stores if a.name == "head/input")
    first = next(i for i, line in enumerate(F.program.lines) if X.array.buffer in line.writes)
    F.program.lines[:] = [
        line
        for line in F.program.lines[: first + 1]
        if not any(b.name.startswith("head/") for b in line.writes if line.fields.get("name") == "fetch")
    ]
    F.late_calls = [call for call in F.late_calls if call[0] in F.program.lines]
    made = SimpleNamespace(F=F, config=settings)
    torch.save(
        torch.cat([rows(x, own) for own, (x,) in runs(made, [X.array], weights, requests, out)]),
        open(out / "function", "wb"),
    )


def capped(sums):
    starts, _, slopes, zeros, lifts = (torch.tensor(x, device=sums.device) for x in CAP.curve.values())
    u = sums >> CAP.cut
    piece = torch.bucketize(u, starts, right=True) - 1
    return slopes[piece] * (u - zeros[piece]) + lifts[piece]


def compare(checkpoint, weights, requests, out):
    model, own = Released(checkpoint, "cuda"), json.loads((weights / "model.json").read_text())
    head, used, requests = model.head(), own["ends"]["used"], list(map(json.loads, open(requests)))
    lines = numbers(weights / "head/lines", 2).view(len(head), -1).cuda().double()
    reply = torch.cat([torch.arange(1, len(r["prompt"] + r["reply"]) - 1) >= len(r["prompt"]) - 1 for r in requests])

    def logits(name, x):
        if name == "function":
            sums = (x.cuda().double() @ lines.T).long()
            return (capped(sums) if own["config"]["capped"] else sums).double() * own["config"]["gain"] / 2**UNIT
        z = x.cuda().float() @ head.float().T
        return (model.cap * (z / model.cap).tanh() if model.cap else z).double()

    for name in "bfloat16", "function":
        figures = []
        for a, b in zip(
            torch.load(out / "float32", weights_only=True).split(512),
            torch.load(out / name, weights_only=True).split(512),
            strict=True,
        ):
            p, q = (z[:, :used].log_softmax(1) for z in (logits("float32", a), logits(name, b)))
            figures.append(torch.stack([(p.exp() - q.exp()).abs().amax(1), (p.exp() * (p - q)).sum(1)]).float().cpu())
        gap, divergence = torch.cat(figures, 1)
        torch.save((gap, divergence), open(out / f"{name}.gaps", "wb"))
        for kind, at in ("all tokens", slice(None)), ("replies", reply):
            print(
                f"{name}, {kind}: gap at 99.5% {gap[at].quantile(0.995):.4f}, mean {gap[at].mean():.5f}; KL x 10^5 {1e5 * divergence[at].mean():.1f}"
            )


if __name__ == "__main__":
    torch.set_grad_enabled(False)
    step, first, *paths = sys.argv[1], sys.argv[2], *map(Path, sys.argv[3:])
    fresh(paths[-1])
    if step in ("float32", "bfloat16"):
        floats(step, first, *paths)
    else:
        {"function": function, "compare": compare}[step](first, *paths)
