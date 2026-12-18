# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Long requests that weigh all keys (functions/planes/whole.py), on made-up weights.

    python3 tests/long/whole.py [--cards 2] [--slots 1] [--positions 512] [--chunk 512] [--keys 128] [--layers 2] [--heads 2] [--queries 2] [--pairs 12] [--halves] [--safeguard [--clamps | --stated]] [--own] check|same|forced|calls|plan|prove|ranges

The tasks are those of tests/ints.py, and forced that of functions/ints/outcomes.py. With --own the prover runs its own file, in which all that can be is made again. same compares the first chunk's rows and logits with functions/ints, under the short settings and in a short room, and all rows' o with the rule spelled row by row and with softmax.
--stated adds further probes, bounds, a policy and a classifier, for two slots, and spelled plans the one-time program of a public pattern. With --finer 9 the words of flat rows take 64 bits, as at full size. With --halves the curve is that of cells.json, not of wider.json.
"""

import argparse
import json
import subprocess
import sys
from functools import partial

import numpy as np

import batches
import ints
from functions.ends import once, safeguard, spelled
from functions.ends.model import as_logits
from functions.ints import model, outcomes
from functions.ints.cells import CODE, exp_cells, lengthened, served, wider
from functions.ints.rules import Llama
from functions.ints.settings import HEAD, curve_planes, curve_value
from functions.ints.small import SmallLlama, SmallRanges
from functions.planes.small import SmallWhole
from plan.audit import audit
from plan.check import Trace, check
from plan.equation import SHORT
from row import STATED


def write(folder, shape, requests, positions, layers=2, chunk=512, chunks=8, code=wider, **join):
    """Returns the settings for short and for long requests. Odd layers are global."""
    short = served(ints.made_up_settings(shape, layers), "unsigned")
    for i, layer in enumerate(short["layers"]):  # So steep that some segments count 0.
        layer["exp"] = exp_cells(14 if i % 2 else 11, code=code)
    ints.write_weights(folder, short, requests, positions)
    for path in folder.glob("layer*/q"):  # The last head's rows are flat.
        lines = np.fromfile(path, np.int8).reshape(shape["queries"] * shape["key_heads"], -1)
        lines[-1] = 0
        lines.tofile(path)
    (folder / "settings.json").write_text(json.dumps(long := lengthened(short, chunk, chunks, **join)))
    return short, long


def with_loud_v(folder, settings):
    """Only the last layer's v is halved by a clamp, on a few rows, and not in the second request, which is short."""
    settings["layers"][-1]["v"]["shift"] -= 1
    (folder / "settings.json").write_text(json.dumps(settings))
    (np.fromfile(path := folder / f"layer{len(settings['layers']) - 1}/v", np.int8) * 0.9).astype(np.int8).tofile(path)
    requests = [json.loads(line) for line in open(folder / "requests")]
    for i, r in enumerate(requests):
        r["reply"] = [10 + x % 1000 for x in r["reply"][: 3 if i else None]]
    (folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))


def with_loud_padding(folder, F, layers):
    """A line of the last v follows a row behind the second text, so a clamp acts there too, and must not count."""
    requests, normed = [json.loads(line) for line in open(folder / "requests")], []

    def call(name, args, bufs, config):
        model.call(name, args, bufs, config)
        if name == "ints_norm":
            normed.append(bufs["features"].copy() if "features" in bufs else None)

    Trace(F, {}).run(call, folder, config := F.program.header["config"] | {"request_lines": requests})
    v = np.fromfile(path := folder / f"layer{layers - 1}/v", np.int8).reshape(-1, 2 * config["width"])
    v[0] = 24 * np.sign(normed[2 * layers - 2].reshape(-1, v.shape[1])[-1])
    v.tofile(path)
    (trace := Trace(F, {})).run(model.call, folder, config)
    marks = trace.evaluate(F.limits.marks([t for t in F.tables if t.name.endswith("/keys")][-1]), F.limits.guard.T)
    second, live = (
        marks.swapaxes(0, 1).reshape(len(requests), -1)[1] != 0,
        len(requests[1]["prompt"] + requests[1]["reply"]) + 3,
    )
    print("the second request rings on", second[:live].sum(), "live and", second[live:].sum(), "dead rows", flush=True)
    assert second[live:].any() and not second[:live].any()


def rooms(slots, heads, chunk, pairs=1.5):
    """So small that a tick takes few pairs of segments."""
    return dict(rooms=[10 * pairs * slots * heads * chunk**2] * 4, arriving=1)


def streams(F, folder, requests, watch=lambda *call: None):
    """The sums ahead of each norm and the logits, by card, slot and position."""
    found, logits, config = [], {}, F.program.header["config"]

    def call(name, args, bufs, config):
        model.call(name, args, bufs, config)
        watch(name, args, bufs)
        if name == "ints_norm":
            found.append(bufs["sum"].reshape(config["cards"], config["slots"], config["positions"], -1).copy())
        if name == "ends_logits":
            logits[args["first"]] = as_logits(args, bufs["logits"]).copy()

    Trace(F, {}).run(call, folder, config | {"request_lines": requests})
    return [*found, np.concatenate([logits[i] for i in sorted(logits)], 1).reshape(*found[0].shape[:3], -1)]


def by_row(args, q, k, v, scale, t, step):
    """o of the query at position t, and how far its segments are lowered."""
    chunk, join, octave = args["chunk"], args.get("join"), 2 << args["exp"]["cell"]
    scores, total, mix, lowered = k[: t + 1] @ q, 0, 0, []
    chunk = args["from"] if t < args.get("from", 0) else chunk
    first = t - t % (chunk * args["within"] if join else chunk)
    top = scores[first:].max()
    for start in range(first, t + 1, chunk):
        own, e = scores[start : start + chunk], 0
        while top - own.max() > (e + 1) * octave:
            e += 1
        planes = curve_planes(args["exp"], top - e * octave - own)
        P = np.prod([curve_value(form, planes) for form in args["exp"]["forms"]], 0).astype(object)
        G = [*join["weights"][e:], 0][0] if join else 1
        total, mix = total + G * P.sum(), mix + G * (P @ v[start : start + len(P)])
        lowered.append(e)
    c = 1 << join["finer"] if join and t - first < chunk else 1
    m = (2 * scale + c * total) // (2 * c * total)
    exact = 2.0 ** ((scores[first:] - top) / octave * step)
    return c * m * mix + (1 << args["shift"] - 1) >> args["shift"], exact @ v[first : t + 1] / exact.sum(), lowered


def same(F, settings, o, folder):
    requests, n, lowered, errors = list(map(json.loads, open(folder / "requests"))), o.cards * o.positions, [], []

    def watch(name, args, bufs):
        if name == "ints_attend":
            q, k, v, out = (
                bufs[x].reshape(o.cards, o.slots, n, -1, o.heads // o.cards, HEAD) for x in ("q", "k", "v", "o")
            )
            scale = np.reshape(np.array(args["scale"], object), (-1, o.cards, o.heads // o.cards))
            for card, slot, t, query, head in np.ndindex(q.shape[:-1]):
                if t % 7 == 0 or (t + 1) % o.keys < 2:
                    s = scale[query, card, head]
                    y, exact, e = by_row(
                        args,
                        q[card, slot, t, query, head],
                        k[card, slot, :, 0, head],
                        v[card, slot, :, 0, head],
                        s,
                        t,
                        1 if o.halves else 2 ** wider["shift"] / wider["times"],
                    )
                    assert (y == out[card, slot, t, query, head] + 128).all(), (args["chunk"], t)
                    exact *= s / 2 ** args["shift"]
                    errors.append(np.linalg.norm(y.astype(float) - exact) / np.linalg.norm(exact))
                    lowered.extend(e)

    long, rows = streams(F, folder, requests, watch), min(o.chunk, n)
    print(
        "segments by octaves:",
        np.bincount(np.minimum(lowered, 30)).tolist(),
        f"; o is off softmax by {max(errors):.3f} at most",
    )
    same = min(rows, o.chunk - 1)  # A chunk's last row takes the next warmth.
    cut = [r | {"reply": r["reply"][: rows - len(r["prompt"])]} for r in requests]
    for kind, own in zip((Llama, SmallLlama), settings):
        for a, b in zip(long, streams(kind(own, 1, o.slots, rows, plan=False, toy=True).F, folder, cut), strict=True):
            assert (a.swapaxes(0, 1).reshape(o.slots, n, -1)[:, :same] == b[0][:, :same]).all() and b.any()
    assert max(errors) < 0.05 and (n == rows or max(lowered) > o.live + 1)
    print("the same")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("task", choices=["check", "same", "calls", "plan", "prove", "ranges", "forced", "spelled"])
    for name, default in dict(
        cards=2, slots=1, positions=512, layers=2, chunk=512, keys=128, live=22, finer=9, heads=2, queries=2
    ).items():
        parser.add_argument(f"--{name}", type=int, default=default)
    parser.add_argument("--pairs", type=float, default=12)
    parser.add_argument("--set", type=json.loads, default={}, help="the engine's settings")
    for flag in "safeguard", "own", "halves", "clamps", "stated":
        parser.add_argument(f"--{flag}", action="store_true")
    o = parser.parse_args()
    if o.safeguard and o.task in ("check", "same"):
        parser.error("only a plan works out the safeguard's numbers")
    out = (
        ints.ROOT
        / f"out/whole-{o.queries}x{o.heads}-{o.cards}x{o.slots}x{o.positions}-{o.layers}-{o.chunk}-{o.keys}{'-clamps' * o.clamps}{'-stated' * o.stated}-{o.task}"
    )
    for folder in "keep", "replay":
        (out / folder).mkdir(parents=True, exist_ok=True)
    shape, weights = ints.SIZES["small"][0] | {"queries": o.queries, "key_heads": o.heads}, out / "weights"
    short, settings = write(
        weights,
        shape,
        o.slots,
        o.cards * o.positions - 4 * o.safeguard,
        o.layers,
        o.chunk,
        code=CODE if o.halves else wider,
        keys=o.keys % o.chunk,
        live=o.live,
        finer=o.finer,
    )
    if o.clamps:
        with_loud_v(weights, settings)
    guard = {"question": 3, "clear": 9, "window": 2} | (STATED if o.stated else {}) if o.safeguard else None
    if o.safeguard:
        n = len(guard.get("pools", "1"))
        probes = ints.random.integers(-99, 99, (o.layers + 1, n, shape["width"]))
        further = [*range(n), 5, *range(6)] * o.stated  # biases and the classifier's prompt
        safeguard.write(weights, probes, [0] * n, [1] * n, [3, 1, 4], safeguard.made_up(1280), further)
    if o.stated:  # One text, which ends on the second card, and room for its classifier.
        text = json.loads(next(open(weights / "requests")))
        (weights / "requests").write_text(json.dumps(text | {"reply": text["reply"][: o.positions + 90]}) + "\n")
        (weights / "prompt").write_text(str([5, *range(6)]))
    if o.task == "spelled":  # the safeguard's one-time program with a public pattern
        (out / "tapes").mkdir(exist_ok=True)
        file = spelled.written({i: b"%x" % i for i in range(1280) if i != 5})
        (out / "tapes" / spelled.digest(file)).write_bytes(file)
        guard |= dict(expressions=["7f", None], joined=[True, True], token_bytes=spelled.digest(file))
    F = partial(
        SmallWhole,
        settings,
        o.cards,
        o.slots,
        o.positions,
        toy=True,
        group=4,
        safeguard=guard,
        **rooms(o.slots, shape["queries"] * shape["key_heads"] // o.cards, o.keys, o.pairs) | SHORT | o.set,
    )
    if o.clamps:
        with_loud_padding(weights, F(plan=False).named(), o.layers)
    F = F(plan=o.task not in ("check", "same", "calls", "forced")).named()
    print("pieces:", *(t.name for t in F.tables if t.name.endswith("scores")))
    receipts = ["--receipts", out / "receipts", *["--openings", out / "openings"] * o.safeguard]
    options = ["--test-keys", "--keep", out / "keep", "--weights", weights]

    def run(*words):
        subprocess.run([ints.ROOT / words[0], *words[1:]], check=True)

    def prove(name):
        program = out / (f"{name}.jsonl" + ".own" * (o.own and name == "proof"))
        by_model = ["--requests", weights / "requests", "--replay", out / "replay", "--model", model.__file__]
        run(
            "cpu/prove",
            program,
            out / f"{name}.proof",
            *options,
            *receipts,
            *by_model,
            "--trace",
            out / f"{name}.trace",
        )

    if o.task == "check":
        sys.exit(
            not check(F, model.call, weights, {"request_lines": list(map(json.loads, open(weights / "requests")))})
        )
    if o.task == "same":
        return same(F, (short, settings), o, weights)
    if o.task == "forced":
        return outcomes.check(settings, F.program.header | {"form": F.program.header["model"]}) or print("ok")
    if o.task == "calls":
        F.program.write(out / "calls.jsonl")
        return prove("calls")
    F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    print(F.report())
    if F.program.owned:
        F.program.room = -1 if o.own else F.program.room
        F.program.write_own(out / "proof.jsonl")
    if o.task == "plan":
        return
    if o.task == "spelled":
        once.plan(out / "setup.jsonl").write(out / "guard.jsonl")
        assert "passed" in (report := audit(out / "guard.jsonl")), report
        return print("ok")
    if o.stated:
        batches.main(out / "proof.jsonl", weights / "requests", out / "batches", weights / "prompt")
        (out / "batches/0").replace(weights / "requests")
    if o.task == "ranges":
        SmallRanges(settings, o.cards, 1, 32, toy=True, group=4, **SHORT).named().finish(out / "ranges.jsonl")
        receipts.clear()
    run("tests/commit.py", out / "setup.jsonl", out / "setup.proof", *options)
    prove(name := "proof" if o.task == "prove" else "ranges")
    run(
        "verifier/target/release/verifier",
        "--toy",
        out / f"{name}.jsonl",
        out / f"{name}.proof",
        "--keep",
        out / "keep",
        *receipts,
    )


if __name__ == "__main__":
    main()
