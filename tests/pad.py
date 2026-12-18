# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up Llama 4 and one that is smaller in every size are converted into one frame, and proved by one program.

    python3 tests/pad.py

Both answer greedily in floats. Each proof must give its own model's replies a score under two nats, and not the other's.
"""

import json
import re
import subprocess
import sys
from dataclasses import replace
from pathlib import Path

import torch

import ints_convert as toy
from functions.ints import convert, frame, measure, model, pad

ROOT, POSITIONS = Path(__file__).resolve().parent.parent, 32
RECIPE = replace(
    convert.RECIPES["twelve"], sum=990_000, v_shift=6, octave=((0, 13),), outer_shift=41, router_unit=26, head_unit=19
)
SMALLER = dict(WIDTH=448, HEADS=1, KEY_HEADS=1, NEURONS=200, EXPERTS=3, LAYERS=2)


def greedy_requests(folder, count):
    floats, tokens = measure.Model(folder, folder), torch.randint(toy.WORDS, (count, 4)) * torch.arange(4).sign()
    layers, get = [floats.layer(i) for i in range(floats.release.layers)], floats.release.get
    while tokens.shape[1] <= POSITIONS:
        x = get("model.embed_tokens.weight")[tokens].float()
        for layer in layers:
            x, _ = layer(x)
        tokens = torch.cat([tokens, (x[:, -1:] @ get("lm_head.weight").float().T).argmax(-1)], 1)
    return [{"seed": "00" * 32, "temperature": 0, "prompt": x[:4], "reply": x[4:]} for x in tokens.tolist()]


def main():
    torch.manual_seed(0)
    out, convert.Rounder.GRID_BITS = ROOT / "out/pad", 10
    toy.write_model(out / "model0")
    vars(toy).update(SMALLER)
    toy.write_model(out / "model1")
    large, models = convert.Release(out / "model0"), []
    for i in 0, 1:
        convert.main(
            ["", f"{out}/{i}"], pad.Converter(pad.Padded(out / f"model{i}", large.shape, large.layers), RECIPE)
        )
        words = {"vocabulary": toy.WORDS, "lines": 1280, "start": 0, "stops": [7]}
        models.append(json.loads((out / f"{i}/settings.json").read_text()) | {"words": words})
    (out / "requests").write_text(
        "".join(json.dumps(x) + "\n" for i in (0, 1) for x in greedy_requests(out / f"model{i}", 2))
    )

    both = frame.make(*models, positions=POSITIONS)
    frame.Framed(both, 2, 2, POSITIONS, toy=True).F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    for i, settings in enumerate(models):
        frame.fill(settings, both, own := out / str(i), POSITIONS)
        public = ["--keep", own, "--receipts", own / "receipts"]
        options = [*public, "--test-keys", "--weights", own, "--requests", out / "requests"]
        subprocess.run([ROOT / "tests/commit.py", out / "setup.jsonl", own / "proof", *options], check=True)
        subprocess.run(
            [
                ROOT / "cpu/prove",
                out / "proof.jsonl",
                own / "proof",
                *options,
                "--replay",
                own,
                "--model",
                model.__file__,
            ],
            check=True,
        )
        print(
            said := subprocess.check_output(
                [ROOT / "verifier/target/release/verifier", "--toy", out / "proof.jsonl", own / "proof", *public],
                text=True,
            )
        )
        assert [int(g) < 2 << 10 for g in re.findall(r"G (\d+)", said)] == [i == 0] * 2 + [i == 1] * 2


if __name__ == "__main__":
    sys.exit(main())
