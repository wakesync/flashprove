# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Two made-up models with unlike fitted numbers are proved by one program.

    python3 tests/frame.py [--cards 2] [--size small]

The verifier must accept both, and refuse bounds that are too low.
"""

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ints import SIZES, made_up_settings, write_weights
from functions.ints import frame, model
from functions.ints.cells import with_cells


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cards", type=int, default=2)
    parser.add_argument("--size", choices=SIZES, default="small")
    parser.add_argument("--cells", action="store_true")
    o = parser.parse_args()
    (shape, slots, positions), out = SIZES[o.size], ROOT / f"out/frame-{o.size}{o.cards}"
    models = [made_up_settings(shape, 2) for _ in range(2)]
    models = [with_cells(model, bent=True) for model in models] if o.cells else models
    models[1]["rotary"]["theta"] = 10_000
    for layer in models[1]["layers"]:
        layer["inner"]["eps"], layer["keep"] = 10**9, 3

    both = frame.make(*models, positions=positions)
    for i, settings in enumerate(models):
        write_weights(out / str(i), settings, o.cards * slots, positions)
        frame.fill(settings, both, out / str(i), positions)
    F = frame.Framed(both, o.cards, slots, positions, toy=True, widest_rider=120).F
    F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    print(F.report())

    frame.FramedRanges(both, o.cards, slots, positions, toy=True).F.finish(out / "ranges.jsonl")

    def accepted(own, program=out / "proof.jsonl"):
        options = [
            "--test-keys",
            "--keep",
            own,
            "--weights",
            own,
            "--requests",
            own / "requests",
            "--receipts",
            own / "receipts",
        ]
        subprocess.run([ROOT / "tests/commit.py", out / "setup.jsonl", own / "proof", *options], check=True)
        subprocess.run(
            [ROOT / "cpu/prove", program, own / "proof", *options, "--replay", own, "--model", model.__file__],
            check=True,
        )
        return not subprocess.call(
            [
                ROOT / "verifier/target/release/verifier",
                "--toy",
                program,
                own / "proof",
                "--keep",
                own,
                *["--receipts", own / "receipts"] * (program.stem == "proof"),
            ]
        )

    assert accepted(out / "0") and accepted(out / "0", out / "ranges.jsonl") and accepted(out / "1")
    for word in "curve", "q_length", "middle":  # A bound that is too low fails the one-time proof.
        file = out / "0/layer1/words" / word
        kept = file.read_bytes()
        file.write_bytes(bytes(len(kept)))
        assert not accepted(out / "0", out / "ranges.jsonl"), ("false accept", word)
        file.write_bytes(kept)


if __name__ == "__main__":
    main()
