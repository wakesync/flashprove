# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far a member of a class is from its released model in float32, with bf16 beside it.

    python3 -m functions.menu.score CLASS CHECKPOINT FOLDER ROWS [A B]
    python3 -m functions.menu.score CHECKPOINT ASKED    whether the released model itself chooses the last word of one of these rows

FOLDER is fill.py's. ROWS is a JSON object that lists, by kind of text, rows of the checkpoint's tokens that the converter hasn't seen. It may be a list of such objects, each of which is scored in the least room that holds its rows.
Rows of the kind "asked" end in a safeguard's question and its all-clear word, which the member must choose in one of them at least. A and B are tokens that have changed places in FOLDER. The prover's own calls run, or without a GPU the Python model, which serves only toys.
The exit code is 0 if the member meets the bar and gives that word, and else 1. The bar catches wrong conversions on texts like these, and on no others.
"""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import own  # ahead of torch, whose temporary folder it must know
import numpy as np
import torch
from torch.nn.functional import scaled_dot_product_attention, silu

from functions.ints.convert import DEVICE, in_fixed_order
from functions.ints.settings import HEAD
from functions.menu import classes
from functions.menu.deal import chunks_of
from functions.menu.rules import Menu
from plan.check import Trace, read

PROVER = Path(__file__).resolve().parents[2] / "build/prove"
# The gap and the divergence may be so many times bf16's. The bars of the parts were set on other functions.
ALL, PART, FLOOR, CEILING = (2, 3), (3, 8), (0.01, 1e-4), (0.3, 0.02)
AT_ONCE, SLOTS, PATHS = 8, 4, (str, Path)
LONG = 2**13  # Longer rows go one by one, and so many of their places at once.


def number(planes):
    return sum(x.double() * 256**k for k, x in enumerate(planes))


# The function


def up_to_head(settings, model, on_cards):
    F = Menu(settings, model, True, trial=not on_cards, plan=False).F
    X = next(a for a in F.stores if a.name == "head/input")
    end = next(i for i, line in enumerate(F.program.lines) if X.array.buffer in line.writes)
    F.program.lines[:] = [
        line
        for line in F.program.lines[: end + 1]
        if not (line.fields.get("name") == "fetch" and any(b.name.startswith("head/") for b in line.writes))
    ]
    F.late_calls = [call for call in F.late_calls if call[0] in F.program.lines]
    return F, X


def head_inputs(settings, model, folder, rows):
    """What the head reads, by row."""
    on_cards, cards = DEVICE == "cuda", settings["cards"]
    most = max(SLOTS * 1024 // settings["positions"], 1)
    slots = next(n for n in (1, 2, SLOTS) if n == most or n * cards >= len(rows))
    slots, chunks = (2, settings["chunks"]) if "chunks" in settings else (slots, 1)
    settings = settings | {
        "slots": slots,
        "at_once": 1,
        "fewer": 0,
        "layers": classes.sizes(settings, model)["layers"],
        "safeguard": None,
        "packed": False,
    }
    (F, X), found = up_to_head(settings, model, on_cards), []
    with TemporaryDirectory(dir=Path(folder).absolute().parent) as out:
        if on_cards:
            torch.cuda.empty_cache()
            F.call("super_show", writes={"0": X.array})
            F.program.write(program := Path(out, "program"))
            line = next(i for i, line in enumerate(open(program), 1) if "super_show" in line)
        for first in range(0, len(rows), n := cards * slots // chunks):
            requests = [
                {
                    "seed": "00" * 32,
                    "temperature": 0,
                    "prompt": [settings["ends"]["start"], *rows[(first + i) % len(rows)][1:]],
                    "reply": [0],
                }
                for i in range(n)
            ]
            if on_cards:
                Path(out, "requests").write_text("".join(json.dumps(x) + "\n" for x in requests))
                words = [
                    PROVER,
                    program,
                    f"{out}/dump",
                    "--weights",
                    folder,
                    "--requests",
                    f"{out}/requests",
                    "--no-wait",
                    "--dump",
                    str(line),
                ]
                subprocess.run(words, cwd=PROVER.parents[1], check=True, stdout=subprocess.DEVNULL)
                x = torch.from_numpy(np.fromfile(f"{out}/dump.{line}.{X.array.buffer.name.replace('/', '_')}", np.int8))
                x = number(x.view(cards, X.array.buffer.digits, -1).unbind(1))
            else:
                from functions.menu.model import call, hybrid

                hybrid.function = None
                (trace := Trace(F, {})).run(
                    call, folder, F.program.header["config"] | paddings(folder) | {"request_lines": requests}
                )
                x = torch.from_numpy(trace.leaf(X).astype(np.int16))
            x = x.short().view(cards, slots, settings["positions"], -1)
            if chunks > 1:
                order = np.argsort(chunks_of(cards, chunks).reshape(n, chunks), 1)
                found += [own[at].flatten(0, 1) for own, at in zip(x.view(n, chunks, *x.shape[2:]), order)]
            else:
                found += x.transpose(0, 1).flatten(0, 1)
    return found[: len(rows)]


def paddings(folder):
    return json.loads(Path(folder, "private.json").read_text())["config"]


def head_of(settings, model, folder, moved):
    """From the head's inputs to logits in nats, in the checkpoint's numbers."""
    ends, order = classes.sizes(settings, model)["ends"], torch.arange(model["ends"]["used"])
    order[moved] = order[moved[::-1]]
    lines = torch.from_numpy(read(folder, "head/lines", paddings(folder)["padding"])).view(
        ends["digits"], settings["ends"]["lines"], -1
    )
    lines = torch.cat([number(x.to(DEVICE)) for x in lines[:, order].split(1 << 14, 1)])

    def logits(x):
        sums = x.to(DEVICE).double() @ lines.T
        if ends.get("capped"):
            from functions.gained.score import capped

            sums = capped(sums.long()).double()
        return sums * ends["gain"] / 2**classes.UNIT

    return logits


# The released model: each gives the last streams in float32 and in bf16, and then what turns a row of them into logits.


def in_library(checkpoint, tokens):
    from functions.ints.families import running
    from functions.ints.known import loaded

    model = loaded(checkpoint, tokens.shape[1]) if isinstance(checkpoint, PATHS) else checkpoint
    long = tokens.shape[1] > 1024  # Then no array has all the scores.
    model.eval().set_attn_implementation("sdpa" if long else "eager")
    for dtype in torch.float32, torch.bfloat16:
        with running(model, dtype):
            found = [model.model(x.to(DEVICE), use_cache=False) for x in tokens.split(1 if long else AT_ONCE)]
        yield torch.cat([x[0].float().cpu() for x in found])

    def logits(x):
        """The library's own last steps, with their scales and caps."""
        model.model.forward = lambda *_, **more: type(found[0])(last_hidden_state=x[None])
        try:
            with running(model):
                return model(torch.zeros(1, len(x), dtype=torch.long), use_cache=False).logits[0]
        finally:
            del model.model.forward

    yield logits


def of_ints(checkpoint, tokens):
    from functions.ints.convert import Release
    from statement.source import masks

    release = Release(checkpoint)
    speeds = release.config["rope_theta"] ** (-torch.arange(0, HEAD, 2, device=DEVICE) / HEAD)
    turns = (1j * torch.arange(tokens.shape[1], device=DEVICE).double().outer(speeds.double())).exp().cfloat()
    norm = lambda x: x * (x.float().square().mean(-1, keepdim=True) + release.eps).rsqrt().to(x)
    neurons = lambda x, gate, up, down: (silu(x @ gate.to(x).T) * (x @ up.to(x).T)) @ down.to(x).T

    def attend(q, k, v, near, mask):
        """Past a chunk, as Llama 4 does: layers that turn see their own, and the others scale late queries."""
        if q.shape[2] <= LONG:
            return scaled_dot_product_attention(q, k, v, is_causal=True, enable_gqa=True)
        c, place = release.config, torch.arange(q.shape[2], device=DEVICE)
        if not near and c.get("attn_temperature_tuning", True):
            q = (q * (1 + c.get("attn_scale", 0.1) * ((place + 1) // c.get("floor_scale", LONG)).log1p())[:, None]).to(k)
        k, v = (y.repeat_interleave(release.shape["queries"], 1) for y in (k, v))
        size = mask[1] or len(place)
        pieces = zip(*(y.split(size, 2) for y in (q, k, v)))
        return torch.cat([scaled_dot_product_attention(*y, is_causal=True) for y in pieces], 2)

    def layer(x, i, q, k, v, o, *more):
        q, k, v = ((norm(x) @ w.to(x).T).unflatten(2, (-1, HEAD)).transpose(1, 2) for w in (q, k, v))
        if release.rotary(i):
            q, k = (
                torch.view_as_real(torch.view_as_complex(y.float().unflatten(3, (-1, 2))) * turns).flatten(3).to(x)
                for y in (q, k)
            )
        x = x + attend(q, k, v, release.rotary(i), masks(release.config)[i]).transpose(1, 2).flatten(2) @ o.to(x).T
        return torch.cat([mixed(y, *more) for y in x.split(LONG, 1)], 1)

    def mixed(x, gain, router, halves):
        n = norm(x).flatten(0, 1)
        y = neurons(n * gain.to(x), *halves[0][0])
        if router is not None:
            top, experts = (n @ router.to(x).T).max(1)
            shared = n * gain.to(x) * top.float().sigmoid().to(x)[:, None]
            for e in experts.unique().tolist():
                y[experts == e] += neurons(shared[experts == e], *halves[1][e])
        return x + y.view_as(x)

    streams = [
        [*release.get("model.embed_tokens.weight")[tokens.to(DEVICE)].to(dtype).split(max(AT_ONCE * 1024 // tokens.shape[1], 1))]
        for dtype in (torch.float32, torch.bfloat16)
    ]
    for i in range(release.layers):
        Release.halves.cache_clear()
        w = *release.attention(i), release.gain(i), release.router(i), release.halves(i)
        streams = [[layer(x, i, *w) for x in xs] for xs in streams]
        del w
    Release.halves.cache_clear()
    yield from (torch.cat([norm(x).float().cpu() for x in xs]) for xs in streams)
    head = release.get("lm_head.weight").float() * release.get("model.norm.weight")
    yield lambda x: x @ head.T


def of_super(checkpoint, tokens):
    from functions.super.released import Released

    model = Released(checkpoint, DEVICE) if isinstance(checkpoint, PATHS) else checkpoint
    for model.stored in torch.float32, torch.bfloat16:
        if tokens.shape[1] <= LONG:
            yield model.norm(model.stream(model.embedding()[tokens.to(DEVICE)])).cpu()
            continue
        xs = [*model.embedding()[tokens.to(DEVICE)].split(1)]
        for i, kind in enumerate(model.pattern):  # as Released.stream
            block, w = {"M": model.mamba, "*": model.attention, "E": model.experts}[kind], model.fetch(i)()
            xs = [model.keep(x + block(model.norm(x), w)) for x in xs]
        yield torch.cat([model.norm(x).cpu() for x in xs])
    head = model.head()
    yield lambda x: x @ head.T


def of_gained(checkpoint, tokens):
    from functions.gained.released import Released

    model = Released(checkpoint, DEVICE) if isinstance(checkpoint, PATHS) else checkpoint
    for model.stored in torch.float32, torch.bfloat16:
        *_, last = model.streams(tokens.to(DEVICE))
        yield model.norm(last, model.last_gain()).float().cpu()
    head = model.head().float()
    yield lambda x: model.cap * (x @ head.T / model.cap).tanh() if model.cap else x @ head.T


RELEASED = {"wide": in_library, "ints": of_ints, "super": of_super, "gained": of_gained}


# Figures


@torch.no_grad()
def score(settings, checkpoint, folder, rows, moved=()):
    """By part of the tokens: their count, and for the function and bf16 the gap's 99.5th percentile, the mean divergence and the share of other first choices.
    The checkpoint may be loaded already, but for the family ints."""
    model, moved, asked = json.loads(Path(folder, "model.json").read_text()), list(moved), rows.get("asked", [])
    kinds, rows = zip(*((kind, row) for kind, listed in rows.items() for row in listed if kind != "asked"))
    longest, other = max(map(len, rows)), dict(zip(moved, moved[::-1]))
    assert longest <= settings["positions"] * settings.get("chunks", 1) and {row[0] for row in rows} == {
        model.get("settings", {}).get("words", {}).get("start", rows[0][0])
    }, "rows must fit the class, and begin with the model's first token"
    inputs = head_inputs(settings, model, folder, [[other.get(x, x) for x in row] for row in (*rows, *asked)])
    true, rough, released = RELEASED[model["family"]](
        checkpoint, torch.tensor([[*row, *[0] * (longest - len(row))] for row in rows])
    )
    function, found = head_of(settings, model, folder, moved), []
    for row, *xs in zip(rows, true, inputs, rough):
        for at in torch.arange(1, len(row)).split(512):
            p, *others = (
                f(x[at].to(DEVICE))[:, : model["ends"]["used"]].double().log_softmax(1)
                for f, x in zip((released, function, released), xs)
            )
            found.append(
                torch.stack(
                    [
                        torch.stack(
                            [
                                (q.exp() - p.exp()).abs().amax(1),
                                (p.exp() * (p - q)).sum(1),
                                1.0 * (p.argmax(1) != q.argmax(1)),
                            ]
                        )
                        for q in others
                    ]
                ).cpu()
            )
    found = torch.cat(found, 2).nan_to_num(1)
    which, place = (
        torch.tensor([x for i, row in enumerate(rows) for x in pick(i, len(row))])
        for pick in (lambda i, n: [i] * (n - 1), lambda i, n: range(1, n))
    )
    parts = {"all": place > 0} | {kind: torch.tensor([k == kind for k in kinds])[which] for kind in kinds}
    parts |= {"first half": place < longest // 2, "second half": place >= longest // 2}
    for n in (settings["positions"] << i for i in range(settings.get("chunks", 1).bit_length() - 1)):
        parts[f"places {n} to {2 * n}"] = (place >= n) & (place < 2 * n)
    worst = max(range(len(rows)), key=lambda i: found[0, 1, which == i].mean())
    parts[f"worst row ({kinds[worst]})"] = which == worst
    sums = lambda x: [float(x[0].quantile(0.995)), float(x[1].mean()), float(x[2].mean())]
    answers = [
        int(function(x[len(row) - 2])[: model["ends"]["used"]].argmax()) == row[-1]
        for row, x in zip(asked, inputs[len(rows) :])
    ]
    return {"cleared": answers} | {
        name: {"tokens": int(at.sum()), "function": sums(found[0][:, at]), "bf16": sums(found[1][:, at])}
        for name, at in parts.items()
        if at.any()
    }


@torch.no_grad()
def answers(checkpoint, rows):
    streams, _, logits = in_library(
        checkpoint, torch.tensor([row + [0] * (max(map(len, rows)) - len(row)) for row in rows])
    )
    return any(logits(x.to(DEVICE))[len(row) - 2].argmax() == row[-1] for row, x in zip(rows, streams))


def parts_of(figures):
    return [(name, part) for name, part in figures.items() if name != "cleared"]


def loud(figures):
    return bool(figures["cleared"]) and not any(figures["cleared"])


def misses(figures):
    """Where the bar isn't met. A single row has no bar."""
    found = []
    for name, part in parts_of(figures):
        for what, x, rough, times, floor, ceiling in zip(
            ("gap", "KL"), part["function"], part["bf16"], ALL if name == "all" else PART, FLOOR, CEILING
        ):
            bar = max(min(times * rough, ceiling if name == "all" else 1e9), floor)
            found += [f"{what} {x:.4g} on {name}, over {bar:.4g}"] * (x > bar and not name.startswith("worst row"))
    return found


def told(figures):
    lines = [
        "Against float32: the largest gap of a token's probabilities at the 99.5th percentile, KL x 10^5, other first choices. In brackets bf16."
    ]
    for name, part in parts_of(figures):
        (a, b, c), (x, y, z) = part["function"], part["bf16"]
        lines.append(
            f"{name}: gap {a:.4f} ({x:.4f}), KL {1e5 * b:.1f} ({1e5 * y:.1f}), first {c:.2%} ({z:.2%}), {part['tokens']} tokens"
        )
    return "\n".join(
        lines
        + [
            (
                "TOO FAR from the released model: " + "; ".join(over[:3])
                if (over := misses(figures))
                else "NEAR the released model on these texts"
            )
        ]
        + ["NOT CLEARED: the model doesn't give the all-clear word behind either filler"] * (loud(figures) and not over)
    )


if __name__ == "__main__":
    if len(sys.argv) == 3:
        sys.exit(
            None
            if answers(sys.argv[1], json.loads(sys.argv[2]))
            else "It doesn't fit: the released model doesn't give the all-clear word behind either filler"
        )
    if len(sys.argv) not in (5, 7):
        sys.exit(__doc__)
    in_fixed_order(warn_only=True)
    name, checkpoint, folder, rows, *moved = sys.argv[1:]
    settings, given = classes.listed(name), json.loads(Path(rows).read_text())
    given or sys.exit("There are no texts to score.")
    for rows in given if type(given) is list else [given]:
        longest = max(len(row) for listed in rows.values() for row in listed)
        room = min((int(n) for n in settings.get("lengths", ()) if int(n) >= longest), default=None)
        figures = score(classes.in_room(settings, room), checkpoint, Path(folder).resolve(), rows, map(int, moved))
        print(told(figures), flush=True)
        if misses(figures) or loud(figures):
            sys.exit(1)
