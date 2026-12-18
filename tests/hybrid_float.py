# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Compares the hybrid function with Nemotron's blocks in float32, and with these in bfloat16, on a small model in a larger frame.

python3 tests/hybrid_float.py [setting=value ...]
"""

import sys
import tempfile
from pathlib import Path

import numpy as np
import torch

from hybrid import KINDS, SMALL, Filler, Hybrid, settings, write_weights
from functions.exact.model import floats
from functions.hybrid import model
from functions.super.released import Released
from plan.check import read

OWN = {
    "blocks": "MEM*EME",
    "width": 128,
    "heads": 2,
    "sources": 1,
    "pool": 12,
    "chosen": 3,
    "latent": 64,
    "picked": 96,
    "shared": 160,
    "scan_heads": 2,
    "groups": 1,
}


def ours(config, filler):
    """The first stream and the last."""

    def buffer(x):
        b = F.arrays({"": x})[""].buffer
        return held.setdefault(
            b,
            np.zeros(
                (config["cards"] if b.each else 1, b.n),
                {"int": np.uint16 if b.bf16 else int, "raw": np.uint8}.get(b.kind, np.uint32),
            ),
        )

    F, held = Hybrid(config, plan=False).run(), {}
    for line in F.program.lines:
        if line.fields.get("name") == "fetch":
            held[line.writes[0]] = (
                read(filler.folder, line.fields["args"]["file"], filler.padding)
                .view(np.uint16)
                .reshape(-1, line.writes[0].n)
            )
    first = buffer(F.calls[0][2]["in"])
    first.flat = read(filler.folder, f"input{first.size // config['width']}/x", {}).view(np.uint16)
    for name, args, reads, writes in F.calls:
        if name not in ("exact_lay", "exact_squares"):
            model.call(
                name,
                args,
                bufs := {role: buffer(x) for role, x in (reads | writes).items()},
                F.program.header["config"],
            )
        if name == "hybrid_add":
            last = bufs["out"]
    return (
        torch.tensor(floats(x, config["positions"], config["width"])[..., : filler.about["width"]]).float()
        for x in (first, last)
    )


with tempfile.TemporaryDirectory(dir="out") as folder:
    config = SMALL | {"kinds": ["ME", "ME", "", "*E", "ME"], "width": 256, "pool": 16, "chosen": 4} | settings(sys.argv)
    write_weights(
        config | {"model": OWN | config.pop("model", {})}, Path(folder), lambda shape: KINDS["usual"](shape) * 0.7
    )
    (filler := Filler(config, f"{folder}/checkpoint", folder)).fill()
    first, last = ours(config, filler)
    true = (released := Released(f"{folder}/checkpoint", "cpu")).stream(first)
    released.stored = torch.bfloat16
    errors = [((x - true).norm(dim=-1) / true.norm(dim=-1)).median() for x in (last, released.stream(first))]
print("The median token is off by %.4f, and with bfloat16 stores by %.4f." % tuple(errors))
sys.exit(not errors[0] < errors[1])
