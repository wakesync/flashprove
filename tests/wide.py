# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Two made-up models in one wide frame: a Llama 4, and one that has everything switched on in some layer.

    python3 tests/wide.py [--cards 2] [--size small|medium] [--late] [--packed] TASK

check tests the rules on the Python model, and unique that each table has one setting. calls writes a program of the
pass alone and each model's trace, for cpu/diff.py. prove proves both on the CPU and verifies, and ranges does so for
the one-time proof.
"""

import argparse
import json
import subprocess
import sys

sys.path.insert(1, sys.path[0])
import ints
from functions.ints import frame, model, wide
from functions.ints.settings import HEAD, SHARE_SHIFT, SHARE_UNIT, save, weight_digits
from functions.ints.widen import Widened
from plan.check import check

ROOT, random, LAYERS = ints.ROOT, ints.random, 4
ENGINE = dict(
    toy=True, widest_rider=264, weight_rate_bits=1, weight_tails=2**12, weight_running=2**15 - 2**12, weight_shape=2**16
)
WORDS = {"vocabulary": 1536, "lines": 1536, "start": 1535, "framed": True}
# The frame, the models' width, slots and positions.
SIZES = {
    "small": (dict(width=768, queries=2, key_heads=4, block=128, experts=16, ranks=4), 640, 2, 64),
    "medium": (dict(width=5376, queries=5, key_heads=8, block=128, experts=256, ranks=12), 5120, 1, 256),
}


def made_up(shape, layers):
    settings = ints.refine(ints.made_up_settings(shape, 2))
    dense, routed = settings["layers"]
    dense["o"]["scale"][0] = int(1.999 * 2**40)  # Its o fills the planes.
    routed = dense | {key: routed[key] for key in ("router", "halves", "keep")}
    return settings | {"layers": [routed if kind == "R" else dense for kind in layers]}


def llama(shape, width):
    return made_up(
        {
            "width": width,
            "queries": shape["queries"],
            "key_heads": shape["key_heads"],
            "dense": 2048,
            "neurons": 1024,
            "experts": 8,
        },
        "DRD",
    )


def other(shape, width):
    """Three experts by softmax; two by sigmoids and a bonus; two by near logits; and a dense layer."""
    heads, one = 6, 1 << SHARE_SHIFT - SHARE_UNIT + 6
    settings = made_up(
        {"width": width, "queries": 1, "key_heads": heads, "dense": 1280, "neurons": 256, "experts": 7}, "RRRD"
    )

    def head_norms(n):
        return {
            name: {
                "eps": n << 34,
                "target": round(n**0.5 * 2**33),
                "weights": random.integers(2**10, 2**12, heads * HEAD).tolist(),
            }
            for name in "qk"
        }

    def router(chosen, **rule):
        return {
            "chosen": chosen,
            "lift": wide.LIFT,
            "bias": (wide.LIFT + random.integers(-(2**24), 2**24, 7)).tolist(),
        } | rule

    more = [
        router(3, mix=[0, 0, 1], total=[0, part := one * 16 // shape["experts"], one - part])
        | {"norms": head_norms(2), "together": 2, "joined": True, "frequencies": random.random(HEAD).tolist()},
        router(2, mix=[0, 1, 0], total=[one, 0, one], by_sigmoid=1, bonus=random.integers(300, size=7).tolist())
        | {"window": 20, "aside": 3},
        router(2, mix=[0, 0, 1], total=[1, 0, 0], near=one) | {"norms": head_norms(heads), "together": heads},
        {
            "norms": {
                "o": {"eps": 2**56, "target": 2**35, "on": True},
                "down": {"eps": 2**66, "target": 2**37, "on": True},
            }
        },
    ]
    settings["layers"] = layers = [layer | {"more": x} for layer, x in zip(settings["layers"], more)]
    layers[0]["inner"] = layers[0]["inner"] | {"floor": 2**28}
    settings["start"]["floor"] = 15_000
    return settings


def write_weights(folder, settings, slots, positions):
    ints.write_weights(folder, settings, slots, positions)
    shape = settings["shape"]
    for i, key, inputs in [(1, "o", 6 * HEAD), (3, "o", 6 * HEAD), (3, "down", shape["dense"])] * (
        "more" in settings["layers"][0]
    ):
        save(
            folder / f"layer{i}/second_{key}",
            random.integers(-99, 99, (shape["width"], inputs)),
            weight_digits(f"second_{key}"),
        )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("task", choices=["check", "unique", "calls", "plan", "prove", "ranges"])
    parser.add_argument("--cards", type=int, default=2)
    parser.add_argument("--size", choices=SIZES, default="small")
    for flag in "late", "packed", "frugal":
        parser.add_argument(f"--{flag}", action="store_true")
    o = parser.parse_args()
    (shape, width, slots, positions), out = SIZES[o.size], ROOT / f"out/wide-{o.size}{o.cards}"
    shape = shape | {"dense": 18 * shape["block"], "neurons": 18 * shape["block"], "shelves": 8 + o.cards}
    models = [Widened(kind(shape, width), shape, LAYERS, o.cards, WORDS) for kind in (llama, other)]
    public = frame.make(*(m.settings for m in models), positions=positions, kind=wide.MeasuredWide)
    for i, m in enumerate(models):
        write_weights(out / f"narrow{i}", m.small, o.cards * slots, positions)
        m.fill(public, out / f"narrow{i}", out / str(i), positions)
    lengths = [20, 30] * o.cards * slots if o.packed else [positions] * o.cards * slots
    requests = [
        {
            "seed": random.bytes(32).hex(),
            "temperature": 256,
            "prompt": [WORDS["start"], 3],
            "reply": random.integers(1248, size=n - 1).tolist(),
        }
        for n in lengths
    ]
    requests = ints.batch(requests, o.cards * slots, positions // 32, 0) if o.packed else requests
    (out / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))

    sizes, options = (public, o.cards, slots, positions), ENGINE | {"plan": o.task in ("plan", "prove", "ranges")}
    options |= {"frugal": True, "room": -1} if o.frugal else {}
    F = (
        wide.FramedWideRanges(*sizes, **options)
        if o.task == "ranges"
        else wide.FramedWide(*sizes, late=o.late, packed=o.packed, **options)
    ).F
    if o.task == "unique":
        from plan.unique import check_tables

        return print(check_tables(F))
    program = out / f"{o.task}.jsonl"
    if options["plan"]:
        F.finish(program, setup=out / "setup.jsonl")
        print(F.report().splitlines()[-1])
    elif o.task == "calls":
        F.program.write(program)
    for own in out / "0", out / "1":
        public = ["--keep", own, *["--receipts", own / "receipts", "--layout", own / "layout"] * (o.task != "ranges")]
        prove = [
            *public,
            "--test-keys",
            "--weights",
            own,
            "--requests",
            out / "requests",
            "--replay",
            own,
            "--model",
            model.__file__,
        ]
        if o.task == "check":
            private = json.loads((own / "private.json").read_text())
            call = lambda name, args, bufs, config: model.call(
                name, args | private.get(args.get("private"), {}), bufs, config
            )
            assert check(F, call, own, private["config"] | {"request_lines": requests})
        elif o.task == "calls":
            subprocess.run(
                [ROOT / "cpu/prove", program, own / "proof", *prove, "--trace", own / "calls.trace"], check=True
            )
        elif o.task != "plan":
            for prover, path in ("tests/commit.py", out / "setup.jsonl"), ("cpu/prove", program):
                subprocess.run([ROOT / prover, path, own / "proof", *prove], check=True)
            subprocess.run(
                [ROOT / "verifier/target/release/verifier", "--toy", program, own / "proof", *public], check=True
            )


if __name__ == "__main__":
    main()
