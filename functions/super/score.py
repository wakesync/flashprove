# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far the function is from the released model in float32, with bf16 activations beside it. See FUNCTION.md.

    python3 -m functions.super.score float32 | bfloat16  CHECKPOINT REQUESTS OUT
    python3 -m functions.super.score function WEIGHTS REQUESTS OUT [tally=0] [setting=value ...]
    python3 -m functions.super.score compare | blocks  CHECKPOINT WEIGHTS REQUESTS OUT

The first three leave in OUT what the head reads wherever a reply's token is predicted; "function" runs the prover's own
calls. "compare" prints figures on the next token's probabilities. "blocks" takes a few requests, and prints the noise that each block adds.
"""

import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import torch

from own import fresh
from functions.super import convert, limits
from functions.super.format import CODE_BYTES, LOGIT, LONGEST, WEIGHTS
from functions.super.released import Released
from functions.super.rules import Super, own, settings


def numbers(path, digits, copies=1):
    planes = torch.from_numpy(np.fromfile(path, np.int8)).view(copies, digits, -1)
    return planes[:, 0] if digits == 1 else sum(planes[:, k].long() << 8 * k for k in range(digits))


def runs(made, arrays, weights, requests, out):
    """Runs the prover's calls on one GPU. Yields each batch's requests, and what these arrays hold for them."""
    made.F.call("super_show", writes={str(i): a for i, a in enumerate(arrays)})
    made.F.program.write(out / "program")
    number = next(i for i, line in enumerate(open(out / "program"), 1) if "super_show" in line)
    requests, cards, slots = list(map(json.loads, open(requests))), made.config["cards"], made.config["slots"]

    def read(buffer):
        path = (out / f"dump.{number}.{buffer.name.replace('/', '_')}").replace(out / "dumped")
        x = (
            numbers(path, buffer.digits, cards)
            if buffer.kind == "int"
            else torch.from_numpy(np.fromfile(path, np.int32))
        )
        return x.view(cards, slots, made.config["positions"], -1).transpose(0, 1).flatten(0, 1)

    for i in range(0, len(requests), cards * slots):
        (out / "batch").write_text(
            "".join(json.dumps(requests[(i + k) % len(requests)]) + "\n" for k in range(cards * slots))
        )
        subprocess.run(
            [
                "build/prove",
                out / "program",
                out / "dump",
                "--weights",
                weights,
                "--requests",
                out / "batch",
                "--gpus",
                "1",
                "--no-wait",
                "--dump",
                str(number),
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        yield requests[i:], (read(a.buffer) for a in arrays)


def at_replies(x, requests):
    return torch.cat([row[len(r["prompt"]) - 1 :][: len(r["reply"])] for row, r in zip(x, requests)])


def floats(name, checkpoint, requests, out, at_once=32):
    model, requests, rows = Released(checkpoint, "cuda"), list(map(json.loads, open(requests))), []
    model.stored = getattr(torch, name)
    for i in range(0, len(requests), at_once):
        tokens = torch.tensor([(r["prompt"] + r["reply"] + [0] * LONGEST)[:LONGEST] for r in requests[i : i + at_once]])
        rows.append(at_replies(model.norm(model.stream(model.embedding()[tokens])), requests[i:]).cpu())
    torch.save(torch.cat(rows), open(out / name, "wb"))


def last_rows(made, tensor, *paths):
    return torch.cat([at_replies(x, requests) for requests, (x,) in runs(made, [tensor.array], *paths)])


def function(weights, requests, out, tally=1, **changes):
    made = (limits.Tallied if tally else Super)(
        own(weights) | {"cards": 4, "slots": 24, "ends": own(weights)["ends"] | {"at_once": 2}} | changes, plan=False
    )
    tallies = [out / f"dump.tally{card}" for card in range(made.config["cards"])]
    for path in tallies:
        path.write_text("")
    torch.save(last_rows(made, made.stream.features, weights, requests, out), open(out / "function", "wb"))
    if tally:
        limits.report(tallies)


def gaps(true, head, x, lines):
    """For each place: the largest gap in probability, the divergence, and whether the first choice is another."""
    figures = []
    for a, b in zip(true.split(2048), x.split(2048), strict=True):
        p, q = ((rows.cuda().float() @ w.T).double().log_softmax(1) for rows, w in ((a, head), (b, lines)))
        figures.append(
            torch.stack([(p.exp() - q.exp()).abs().amax(1), (p.exp() * (p - q)).sum(1), p.argmax(1) != q.argmax(1)])
        )
    return torch.cat(figures, 1).float().cpu()


def compare(checkpoint, weights, requests, out):
    head = Released(checkpoint, "cuda").head()
    for name in "bfloat16", "function":
        if (out / name).exists():
            lines = (
                head
                if name == "bfloat16"
                else numbers(weights / "head/lines", WEIGHTS["head"].digits).view(-1, CODE_BYTES * head.shape[1])[: len(head)].cuda()
                / 2**LOGIT
            )
            torch.save(
                gaps(
                    torch.load(out / "float32", weights_only=True),
                    head,
                    torch.load(out / name, weights_only=True),
                    lines,
                ),
                open(out / f"{name}.gaps", "wb"),
            )
    arms = {path.stem: torch.load(path, weights_only=True).cuda() for path in sorted(out.glob("*.gaps"))}

    # Intervals come from drawing whole requests again, the same ones for all.
    lengths = [len(json.loads(line)["reply"]) for line in open(requests)]
    places, drawn = torch.arange(sum(lengths)).cuda().split(lengths), {name: [] for name in arms}
    for picks in [range(len(places)), *np.random.default_rng(0).integers(len(places), size=(1000, len(places)))]:
        at = torch.cat([places[i] for i in picks])
        for name, (gap, divergence, _) in arms.items():
            drawn[name].append(torch.stack([gap[at].quantile(0.995), gap[at].mean(), divergence[at].mean()]))
    for name, figures in drawn.items():
        print(
            "{}: a token's largest gap has the 99.5th percentile {:.4f} and the mean {:.5f}; KL {:.5f};".format(
                name, *figures[0]
            ),
            f"another first choice at {arms[name][2].mean():.2%} of {sum(lengths)} tokens",
        )
    if max(lengths) > LONGEST:
        part = torch.cat([torch.arange(n) // (2 * LONGEST) for n in lengths]).cuda()
        for name, (gap, divergence, _) in arms.items():
            print(
                f"{name}, by 2,048 tokens:",
                "; ".join(
                    f"{gap[part == i].quantile(0.995):.4f} {gap[part == i].mean():.5f} {divergence[part == i].mean():.5f}"
                    for i in part.unique()
                ),
            )
    own = "function" if "function" in arms else name
    for name in sorted(arms.keys() - {own}):
        ratios = (torch.stack(drawn[own]) / torch.stack(drawn[name])).T
        print(
            f"{own} over {name}:",
            "; ".join(f"{r[0]:.3f} ({r[1:].quantile(0.025):.3f} to {r[1:].quantile(0.975):.3f})" for r in ratios),
        )


class Routed(Released):
    """Follows the routes that are given."""

    def choose(self, keys):
        self.flipped = (super().choose(keys).sort()[0] != self.routes.sort()[0]).any(-1)
        return self.routes


def noises(made, model, weights, requests, out, back):
    """Compares each block's stream with that of float32 on the same input. The matrix 'back' leads to the model's units."""
    roles = [
        ["choice"] if "choice" in w else ["out", "step"] * bool({"old_step", "first"} & r.keys())
        for r, w, _ in made.F.recipes
    ]
    requests, arrays = next(
        runs(made, [w[role] for own, (_, w, _) in zip(roles, made.F.recipes) for role in own], weights, requests, out)
    )

    def stream(units=iter(own(weights).get("points") or convert.points(model))):
        return (next(arrays).cuda() * next(arrays).cuda()).double() @ back / 2 ** next(units)[1]

    x, live = stream(), torch.stack([torch.arange(LONGEST) < len(r["prompt"] + r["reply"]) - 1 for r in requests])
    print("Block; noise in millionths of the stream: mean, median; tokens with other experts.")
    for i, kind in enumerate(made.config["pattern"]):
        if kind == "E":
            model.routes = next(arrays).cuda().view(len(x), LONGEST // 32, -1, 32).mT.flatten(1, 2).long()
        true, x = (
            x
            + {"M": model.mamba, "*": model.attention, "E": model.experts}[kind](
                model.norm(x.float()), model.fetch(i)()
            ),
            stream(),
        )
        noise = 1e6 * ((x - true).square().sum(-1) / true.square().sum(-1))[live]
        print(
            f"{i} {kind} {noise.mean():.2f} {noise.median():.2f}",
            int(model.flipped[live].sum()) if kind == "E" else "",
            flush=True,
        )


def blocks(checkpoint, weights, requests, out, **changes):
    made = Super(own(weights) | {"cards": 2, "slots": len(list(open(requests))) // 2} | changes, plan=False)
    noises(
        made,
        Routed(checkpoint, "cuda"),
        weights,
        requests,
        out,
        convert.turn(torch.eye(made.config["width"]).cuda().double()).T,
    )


if __name__ == "__main__":
    step, paths = sys.argv[1], [Path(word) for word in sys.argv[2:] if "=" not in word]
    fresh(paths[-1])
    if step in ("float32", "bfloat16"):
        floats(step, *paths)
    else:
        {"function": function, "compare": compare, "blocks": blocks}[step](*paths, **settings(sys.argv[2:]))
