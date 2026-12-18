# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The integer function on made-up weights and coarse curves.

    python3 tests/ints.py [--cards 2] [--size small|medium|long|real] [--layers FIRST END | --whole] [--balance] TASK

check tests the rules on the Python model. plan writes the programs. prove also proves on the CPU and verifies, and
ranges does so for the one-time proof. calls writes a program of the pass alone and, unless the size is real, its
trace by the Python model, for cpu/diff.py. The size long is one repeated input on 8,192 rows, with a head that weighs all keys alike
and values at their clamp. Give it --cards 1 and 30 GB.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ends import safeguard
from functions.ends.layout import batch
from functions.ints import model
from functions.ints.cells import longer, with_cells
from functions.ints.curves import steps
from functions.ints.ranges import Ranges
from functions.ints.rules import TURNS, Llama
from functions.ints.settings import (
    CODES,
    GROUP,
    HEAD,
    fine_head,
    finer_v,
    holds,
    inner_code,
    is_narrow,
    save,
    stream_code,
    weight_bits,
    weight_digits,
    weight_shapes,
)
from plan.check import check

SIZES = {
    "small": (dict(width=640, queries=2, key_heads=2, dense=512, neurons=256, experts=16), 4, 64),
    "medium": (dict(width=5120, queries=5, key_heads=8, dense=2048, neurons=1024, experts=8), 1, 256),
    "long": (dict(width=640, queries=1, key_heads=2, dense=512, neurons=256, experts=16), 1, TURNS),
    "real": (dict(width=5120, queries=5, key_heads=8, dense=16384, neurons=8192, experts=128), 112, 1024),
}
random = np.random.default_rng(0)


def staircase(functions, low, offset, bits):
    """A curve with a gate for each step, and a form for each function."""
    marks, gates = steps(low, bits)
    forms = []
    for f in functions:
        y = {j: round(f((j + 0.5) * 2 ** (low - bits) - offset)) for j in range(-1, 2**bits + 1)}
        slope = int(f(3 << low) - f(2 << low))
        forms.append(
            {"one": y[0], "below0": y[-1] - y[0]}
            | {marks[j]: y[j] - y[j - 1] for j in marks}
            | {f"over{i}": slope << i for i in range(8)}
        )
    return {"low": low, "offset": offset, "gates": gates, "forms": forms}


def made_up_settings(shape, layers):
    root, heads = shape["width"] ** 0.5, shape["queries"] * shape["key_heads"]
    loud = 1.6 if shape["width"] < 5120 else 1  # So that the clamps act.
    sigmoid = lambda x: (1 + np.tanh(x / 2)) / 2

    def norm(rms, shift, top, unit=None):
        target = round(8 * rms * loud * root) << shift
        return {"eps": 1000, "target": target, "shift": shift, "top": top} | (
            {"gain": round(unit * 2 ** (31 + shift) / target)} if unit else {}
        )

    def scales(n, shift):
        scale = np.rint(random.uniform(300, 800, (n, HEAD // 2)) / root / loud).astype(int).clip(1, 16)
        # Odd layers go without.
        return {"scale": scale.ravel().tolist(), "shift": shift} | (
            {"reach": (7_000_000 * scale.max(1)).tolist()} if shift > 12 else {}
        )

    def half(neurons, last):
        def group(gate):
            lag, slope, lift = random.integers(-3, 12, (3, 7)).tolist()
            return {
                "gate": gate,
                "cut": 9 + gate // 3,
                "line": [int(random.integers(40)), -70],
                "lag": lag,
                "slope": slope,
                "lift": lift,
            }

        return {
            "stages": [[2, 13], [1, 14], [2, 14], [1, 16]],
            "shift": 21,
            "weight": 3,
            "loud": last,
            "groups": [group(int(random.choice([1, 2, 3, 6]))) for _ in range(neurons // GROUP)],
        }

    exp = staircase([lambda x: 2**14 >> 2 * int(max(x, 0) / 2**17)], 20, -1, 3)
    exp["gates"] += [{f"low{15 + i // 4}": 1, f"low{11 + i % 4}": 1} for i in range(8)]
    exp["forms"].append(
        {"one": 480, "below0": 340}
        | {f"low{10 + i}": -3 << i for i in range(7)}
        | {f"gates{7 + i}": i for i in range(8)}
    )

    def layer(i):
        shift = 12 if i % 2 else 21
        return {
            "rotary": i % 2 == 0,
            "q": scales(heads, shift),
            "k": scales(shape["key_heads"], shift),
            "v": {"shift": 7 if loud == 1 else 3, "bits": 15, "top": 6},
            "exp": exp,
            "o": {
                "scale": random.integers(2**40 * 0.7, 2**40 * 1.99, heads).tolist(),
                "shift": 40,
                "weight": 1 + i % 2,
            },
            "inner": norm(91, 30, 4) | {"code": "TWO"} if i % 4 > 1 else norm(59, 30, 6),
            "keep": 1 + i % 2,
            "outer": norm(91, 34, 3, 0.5),
            "router": (
                {"bits": 10, "sigmoid": staircase([lambda x: 1024 * sigmoid(x / 2e6 / root)], 29, 1 << 28, 4)}
                if i % 2
                else None
            ),
            "halves": [half(shape["neurons"], 2), half(shape["neurons"], 3)] if i % 2 else [half(shape["dense"], 1)],
        }

    return {
        "shape": shape,
        "sum": 4_800_000,
        "logit": 4_800_000,
        "rotary": {"theta": 500_000, "amplitude": 512},
        "unit": 15,
        "words": {"vocabulary": 1248, "lines": 1280, "start": 5, "stops": [7]},
        "bits": {"embedding": 23},
        "start": norm(91, 20, 3, 10_000),
        "layers": [layer(i) for i in range(layers)],
    }


def refine(settings):
    """The finer codes and wider weights."""
    for norm in [settings["start"]] + [layer[key] for layer in settings["layers"] for key in ("inner", "outer")]:
        norm["target"] *= 2
    for i, layer in enumerate(settings["layers"]):
        layer["inner"]["code"], layer["q"]["boost"] = "FINEST" if i % 4 > 1 else "FINE", 1 + i % 3
        for half in layer["halves"]:
            half["stages"] += [[1, 17]] * 10
            half["shift"] = 22
            for group in half["groups"]:
                group |= {key: group[key] + [1] * 10 for key in ("lag", "slope", "lift")}
    return settings | {
        "code": "FINEST",
        "bits": {"o": 10, "down": 10, "router": 16, "embedding": 23, "head": 15},
        "unit": 21,
        "logit": 2_100_000_000,
    }


def narrow(settings):
    """Experts of plain bytes, and a finer v."""
    for layer in settings["layers"]:
        layer["v"]["finer"] = 8
        if "code" in layer["inner"]:
            layer["inner"] |= {"code": "FINE", "target": 2 * layer["inner"]["target"]}
            layer["halves"][0]["sum"] = 5_000_000
        for half in layer["halves"][1:]:
            half |= {
                "sum": 5_100_000 << 5,
                "shift": half["shift"] + 5,
                "stages": [[bits, step + 5] for bits, step in half["stages"]],
            }
            for group in half["groups"]:
                group["cut"] += 5
    return settings


def lean(settings):
    """Finer inputs, and fewer planes."""
    for norm in [settings["start"]] + [layer[key] for layer in settings["layers"] for key in ("inner", "outer")]:
        norm |= {"unsigned": 1, "top": 2}
    for norm in [settings["start"]] + [layer["outer"] for layer in settings["layers"]]:
        norm |= {"extra": 2, "carry": 22}
    for layer in settings["layers"][2:]:
        layer["outer"] |= {"extra": 1, "target": layer["outer"]["target"] // 2}
    for i, layer in enumerate(settings["layers"]):
        layer["v"] |= {"finer": 8, "bits": 13, "top": 4}
        layer["o"] |= {
            "bits": 14,
            "down": i % 2,
            "column": 12_000,
            "shift": 36,
            "scale": [x >> 4 for x in layer["o"]["scale"]],
        }
        if "code" in layer["inner"] or i == 1:
            layer["inner"] |= {"code": "FINE", "extra": 2, "target": settings["layers"][0]["outer"]["target"] >> 4}
        for half in layer["halves"]:
            half |= {"sum": 5_000_000, "gate_sum": 4_000_000, "column": 12_000}
            for k, group in enumerate(half["groups"]):
                group["line"] += [k % 2, 9, 5, -2, 1, 1]
                group["lift"], group["spread"] = [40 * x for x in group["lift"]], [90 + k, 100]
    return settings | {"code": "FINE"}


def made_up_weights(key, dims, settings, layer=None):
    def normal(rms, dims, bits=8):
        return (
            np.rint(random.standard_normal(dims, np.float32) * rms)
            .clip(-(2 ** (bits - 1)), 2 ** (bits - 1) - 1)
            .astype(np.int32)
        )

    if len(dims) == 3 and is_narrow(layer):
        one = normal(32, dims[1:]).astype("i1")
        return np.stack([np.roll(one, e, 0) for e in range(dims[0])])
    if len(dims) == 3:
        one = made_up_weights(key[len("routed_") :], dims[1:], settings, layer).astype(
            f"i{weight_digits(key, settings)}"
        )
        return np.stack([np.roll(one, e, 0) for e in range(dims[0])])
    if key == "v" and finer_v(layer):
        return normal(100, dims, 11)
    if key in ("q", "k", "v", "gate", "up"):
        mixes = (10, [[4], [-1]]), (14, [[1, 2], [-2, 0], [1, -1]]), (4.8, [[4], [5]]), (4.8, [[3], [3], [4]])
        rms, mix = dict(zip(CODES.values(), mixes))[stream_code(settings) if key in "qkv" else inner_code(layer)]
        w = mix @ normal(rms, (dims[0], len(mix[0]), dims[1] // len(mix)))
        return (w + normal(0.4 if mix == [[3], [3], [4]] else 0.6, w.shape)).clip(-128, 127)
    bits = weight_bits(key, settings, {})
    return normal(
        {"o": 30 << bits - 8, "down": 33 << bits - 8, "router": 1000, "head": 300}.get(key, 30_000), dims, bits
    )


def write_weights(folder, settings, slots, positions):
    for i, layer in enumerate(settings["layers"]):
        code, norm = stream_code(settings), settings["layers"][i - 1]["outer"] if i else settings["start"]
        w = {
            key: made_up_weights(key, dims, settings, layer)
            for key, dims in weight_shapes(settings["shape"], layer, code).items()
        }
        if "reach" in layer["q"]:  # One head of each is far past it.
            w["q"][:HEAD], w["first_k"][:HEAD] = w["q"][0], 4_000_000
            cap = code.cap(norm, settings["shape"]["width"], settings["sum"])
            w["q"], _ = code.shorten_heads(w["q"], 0, layer["q"], cap, settings["sum"])
            w["k"], w["first_k"] = code.shorten_heads(w["k"], w["first_k"], layer["k"], cap, settings["sum"])
        w["q"][-HEAD:] *= positions < TURNS
        for key, x in w.items():
            save(folder / f"layer{i}/{key}", x, weight_digits(key, settings, layer))
    rows = random.normal(0, 1, (1021, settings["shape"]["width"])) * random.uniform(100, 1000, (1021, 1))
    rows[3], rows[5], rows[7, :2], rows[9] = 0, 1, (16000, -16000), 16000
    rows[5, 11] = 16000
    given = rows[: 1 if positions == TURNS else None].astype(np.int16)
    save(folder / "input", np.resize(given, (slots * positions, rows.shape[1])), 3)
    save(folder / "embedding/lines", np.resize(rows.astype(np.int16), (1280, rows.shape[1])), 3)
    key, features = ("head", 1) if fine_head(settings) else ("q", stream_code(settings).features)
    head = made_up_weights(key, (1248, features * rows.shape[1]), settings).reshape(1248, -1)
    save(folder / "head/lines", np.pad(head, [(0, 32), (0, 0)]), weight_digits("head", settings))
    with open(folder / "requests", "w") as file:
        for x in random.integers(1248, size=(slots, positions + 1)).tolist():
            print(
                json.dumps(
                    {"seed": random.bytes(32).hex(), "temperature": 256, "prompt": [5, *x[1:9]], "reply": x[9:]}
                ),
                file=file,
            )
    (folder / "settings.json").write_text(json.dumps(settings))


def write_packed(out, slots, positions, extra):
    """Shorter requests that share slots. The first comes several times, and should get one score wherever it lies."""
    whole = [json.loads(line) for line in open(out / "weights/requests")]
    short = [
        whole[i % 2 * i % slots] | {"reply": whole[0]["reply"][: [12, 40, 12, 23][i % 4]]}
        for i in range(slots * positions // 32)
    ]
    (out / "packed").write_text("".join(json.dumps(r) + "\n" for r in batch(short, slots, positions // 32, extra)[:-1]))
    return out / "packed"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("task", choices=["check", "calls", "plan", "prove", "ranges"])
    parser.add_argument("--cards", type=int, default=2)
    parser.add_argument("--slots", type=int)
    parser.add_argument("--size", choices=SIZES, default="small")
    parser.add_argument("--layers", type=int, nargs=2, default=[0, 2])
    for flag in "whole", "balance", "packed", "fine", "narrow", "lean", "safeguard", "cells":
        parser.add_argument(f"--{flag}", action="store_true")
    parser.add_argument("--set", type=json.loads, default={}, help="the engine's settings")
    o = parser.parse_args()
    shape, slots, positions = SIZES[o.size]
    shape, slots = shape | ({"experts": 16 * o.cards} if o.size == "real" else {}), o.slots or slots
    out = (
        ROOT
        / f"out/ints-{o.size}-{o.cards}x{slots}{'-fine' * o.fine}{'-narrow' * o.narrow}{'-lean' * o.lean}{'-cells' * o.cells}"
    )
    for folder in "keep", "replay":
        (out / folder).mkdir(parents=True, exist_ok=True)
    settings, saved = made_up_settings(shape, max(o.layers[1], 2)), out / "weights/settings.json"
    settings = refine(settings) if o.fine else narrow(settings) if o.narrow else lean(settings) if o.lean else settings
    if o.cells:
        settings = with_cells(settings, bent=o.fine)
    if o.size == "long":
        for layer in settings["layers"]:
            layer["o"]["scale"][-1], layer["v"]["shift"] = holds(2) - 2 << 26, 1  # The first is the converter's largest.
        o.set["turns"] = TURNS
    settings = longer(settings) if "turns" in o.set else settings  # with --cells
    if (o.task, o.size) != ("plan", "real") and (not saved.exists() or json.loads(saved.read_text()) != settings):
        write_weights(out / "weights", settings, o.cards * slots, positions)

    F = (Ranges if o.task == "ranges" else Llama)(
        settings,
        o.cards,
        slots,
        positions,
        None if o.whole else o.layers,
        plan=o.task not in ("check", "calls"),
        balance=o.balance,
        packed=o.packed,
        safeguard={"question": 3, "clear": 9} if o.safeguard else None,
        toy=o.size != "real",
        widest_rider=264,
        **o.set,
    ).F
    if o.safeguard:  # with --whole and --packed
        safeguard.write(
            out / "weights",
            random.integers(-99, 99, (len(settings["layers"]) + 1, 1, shape["width"])),
            [0],
            [1],
            [3, 1, 4],
            safeguard.made_up(1280),
        )
    requests = (
        write_packed(out, o.cards * slots, positions, 3 * o.safeguard)
        if o.packed and o.task != "plan"
        else out / "weights/requests"
    )
    receipts = ["--receipts", out / "receipts", "--layout", out / "layout", *["--openings", out / "openings"] * o.safeguard] * (o.whole and o.task != "ranges")
    options = ["--test-keys", "--keep", out / "keep", "--weights", out / "weights"]
    by_model = [
        *options,
        *receipts,
        *["--requests", requests] * (o.whole or o.packed),
        "--replay",
        out / "replay",
        "--model",
        model.__file__,
    ]
    if o.task == "check":

        def call(name, args, bufs, config):
            if name in ("fetch", "await"):
                bufs["out"].flat = [1, 256, 65536] @ np.fromfile(out / "weights/input", np.int8).reshape(3, -1)
            else:
                model.call(name, args, bufs, config)

        sys.exit(
            not check(
                F, call, out / "weights", {"request_lines": list(map(json.loads, open(out / "weights/requests")))}
            )
        )
    if o.task == "calls":
        F.program.write(out / "calls.jsonl")
        if o.size != "real":
            subprocess.run(
                [
                    ROOT / "cpu/prove",
                    out / "calls.jsonl",
                    out / "calls.proof",
                    *by_model,
                    "--trace",
                    out / "calls.trace",
                ],
                check=True,
            )
        return print(out)
    F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    print(F.report())
    if o.task != "plan":
        subprocess.run([ROOT / "tests/commit.py", out / "setup.jsonl", out / "setup.proof", *options], check=True)
        subprocess.run(
            [
                ROOT / "cpu/prove",
                out / "proof.jsonl",
                out / "cpu.proof",
                *by_model,
                "--trace",
                out / "cpu.trace",
                *["--check"] * o.balance,
            ],
            check=True,
        )
        subprocess.run(
            [
                ROOT / "verifier/target/release/verifier",
                "--toy",
                out / "proof.jsonl",
                out / "cpu.proof",
                "--keep",
                out / "keep",
                *receipts,
            ],
            check=True,
        )


if __name__ == "__main__":
    main()
