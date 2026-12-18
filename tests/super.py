# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Super on a small made-up model.

    python3 tests/super.py rules FOLDER [setting=value ...]    the model's trace keeps all rules, and is close to float32
    python3 tests/super.py alone FOLDER packed=1 [...]         each request gets the same stream as in a slot of its own
    python3 tests/super.py far FOLDER slots=2 linked=N pattern=MM [...]    requests of several slots get the stream of whole ones
    python3 tests/super.py unique FOLDER [...]                 each prescribed table but the marks has one setting
    python3 tests/super.py calls FOLDER [...]                  writes the weights and a program of the calls alone
    python3 tests/super.py proof FOLDER [...]                  writes the weights and the whole programs

With wild=1 the weights fill their format, so that clamps and the curves' far pieces come into play.
With whole=1 there are requests, embedding, head and a safeguard. With packed=1 shorter requests share the slots, which may have more
rows=N. With once=1 there is also the one-time proof of the weights' format.
tests/prove.py runs the programs. With engine={"moves":true,"few_roots":true} they have the kernel's schedules.
"""

import json
import os
import re
import sys
import zlib
from pathlib import Path

import torch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from alike import alike
from functions.ends import layout, safeguard
from functions.ends.patterns import made_up
from functions.menu.scan_far import FarSuper, counted
from functions.super import convert, model
from functions.super.format import *
from functions.super.ranges import Ranges
from functions.super.released import Released
from functions.super.rules import Super, settings
from plan.check import Trace

SMALL = {
    "cards": 2,
    "slots": 1,
    "positions": 64,
    "width": 256,
    "heads": 4,
    "groups": 2,
    "queries": 8,
    "key_heads": 2,
    "latent": 128,
    "experts": 8,
    "chosen": 3,
    "neurons": 256,
    "shared": 256,
    "downs": "FE" * 24,
    "ends": None,
    "pattern": "MEM*E",
}
SLOW = int(os.environ.get("SLOW", 0))  # lowers most heads' steps and rates
WHOLE = {"ends": {"vocabulary": 256, "lines": 256, "stops": [2]}, "safeguard": {"question": 3, "clear": 9}}
RUNNING = dict(weight_shape=64, weight_running=2**15, running_width=1024, across=True)  # with running=1


class MadeUp(Released):
    sizes = [1.1] * 100

    def __init__(self, c):
        self.c, self.pattern, self.downs, self.file = c, c["pattern"], c["downs"], self
        self.config = {
            "n_groups": c["groups"],
            "n_routed_experts": c["experts"],
            "num_experts_per_tok": c["chosen"],
            "routed_scaling_factor": 1,
            "layer_norm_epsilon": 1e-5,
            "hidden_size": c["width"],
        }

    def fetch(self, i):
        class Tensors:
            __getitem__ = get = lambda _, name: self[f"layers.{i}." + ("norm" if name == "gain" else "mixer." + name)]

        return lambda: self.arrange(self.pattern[i], Tensors())

    def __getitem__(self, name):
        c, coins = self.c, torch.Generator().manual_seed(zlib.crc32(name.encode()))
        d, h, x, q, k = c["width"], c["heads"], c["heads"] * CHANNELS, c["queries"] * HEAD, c["key_heads"] * HEAD
        conv, n, s, l = x + 2 * c["groups"] * STATES, c["neurons"], c["shared"], c["latent"]
        words = (c["ends"] or {}).get("lines", 32)
        shapes = {
            "in_proj": (x + conv + h, d),
            "conv1d.weight": (conv, 1, TAPS),
            "conv1d.bias": (conv,),
            "mixer.norm": (x,),
            "dt_bias|A_log|mixer.D": (h,),
            "out_proj": (d, x),
            "q_proj": (q, d),
            "[kv]_proj": (k, d),
            "o_proj": (d, q),
            "gate.weight": (c["experts"], d),
            "correction": (c["experts"],),
            "fc1": (l, d),
            "fc2": (d, l),
            "shared.*up": (s, d),
            "shared.*down": (d, s),
            "up_proj": (n, l),
            "down_proj": (l, n),
            "norm": (d,),
            "embeddings|lm_head": (words, d),
            "input": (c["cards"] * c["slots"], c["positions"], d),
        }
        w = torch.randn(next(shape for key, shape in shapes.items() if re.search(key, name)), generator=coins)
        if re.search("fc2|shared.*down", name):  # Narrow rows give small sums, which the scales can't make up for.
            w *= d / 8192
        if w.dim() > 1:
            w *= 0.7 if "in_proj" in name else (d / 8192) ** 0.5 / 2 if "conv1d" in name else min(d / 1024, 1) ** 0.5 if "lm_head" in name else 1  # to fit the formats
            return w * (0.5 + torch.rand((*w.shape[:-1], 1), generator=coins)) / w.shape[-1] ** 0.5
        return 1 + w / 4 if "norm" in name else 2 * w - 1 - SLOW * (w < 0.5) if re.search("dt_bias|A_log", name) else w / 8


def make_wild(F, folder):
    """Scales, taps and biases of any size that their format allows."""
    coins = torch.Generator().manual_seed(0)
    for w in (w for commitment in F.commitments for w in commitment.values() if w.name.startswith("layer")):
        key, n = w.name.split("/")[1], w.array.size * (F.card.size if w.card else 1)
        digits, kind, bound, _ = WEIGHTS[key]
        if re.search("^[kv]$|scale|taps|bias|rate|skip|bonus|keep|least", key) and key != "shared_down_scale":
            top = (bound or 256**digits // 255 * 127) // (TAPS if "taps" in key else 1)
            small = torch.rand(n, generator=coins).mul(8).floor().square().neg().div(4).exp2()
            x = (top * small * torch.randn(n, generator=coins).clamp(-1, 1)).trunc()[:, None]
            x = x.abs() if kind == "count" else x
            for key, x in (convert.skips(x / 2**SKIP) if key == "skip" else {key: x}).items():
                convert.write((folder / w.name).with_name(key), key, x)


def make_requests(c, folder):
    coins, slots, spans = torch.Generator().manual_seed(0), c["cards"] * c["slots"], c["positions"] // 32
    texts = torch.randint(WHOLE["ends"]["lines"], (slots, c["positions"] - 4), generator=coins).tolist()
    requests = [{"prompt": x[:20], "reply": x[20:], "seed": 64 * "1", "temperature": 256} for x in texts]
    if c.get("packed"):  # The last is left out, so that a span or more is left over.
        lengths = (
            torch.randint(22, c["longest"] - 4, (slots * spans,), generator=coins) >> torch.arange(slots * spans) % 3
        )
        short = [r | {"reply": r["reply"][: max(n - 20, 1)]} for r, n in zip(requests * spans, lengths.tolist())]
        requests = sorted(
            layout.batch(short, slots, spans, WHOLE["safeguard"]["question"], c["longest"] // 32)[:-1],
            key=lambda r: r["number"],
        )
    (folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
    probes = torch.randint(-(2**14), 2**14, (len(layers_of(c["pattern"])) + 1, 1, c["width"]), generator=coins)
    safeguard.write(folder, probes.numpy(), [0], [1], [5, 6, 7], made_up(WHOLE["ends"]["lines"]))


def laid_out(c, folder):
    """Each span's first span, on (card, slot, span)."""
    spans = c["positions"] // 32
    first = torch.arange(spans).repeat(c["cards"], c["slots"], 1)
    for r in map(json.loads, open(folder / "requests")):
        slot, start = divmod(r["number"], spans)
        first[slot % c["cards"], slot // c["cards"], start : start + layout.spans_of(r, r["extra"])] = start
    return first


def by_request(c, x, folder):
    """The rows of each request and of each span that is left over, from those of all slots."""
    x = x.view(c["cards"] * c["slots"], c["positions"], -1)
    if not c.get("packed"):
        return list(x)
    return [
        part
        for rows, own in zip(x, laid_out(c, folder).flatten(0, 1))
        for part in rows.split((32 * own.unique(return_counts=True)[1]).tolist())
    ]


def run(c, folder):
    """The model's trace and its last stream."""
    made, model.function = (FarSuper if c.get("linked") else Super)(c, plan=False), None
    made.F.finish()
    trace = Trace(made.F, {})
    if made.layout:
        trace.buffer(made.layout.first)[:] = laid_out(c, folder).flatten(1)
    trace.run(model.call, folder, c)
    last = {
        role: torch.tensor(trace.buffer(a)).double()
        for role, a in made.F.recipes[-1][1].items()
        if role in ("out", "step")
    }
    return trace, last["out"].view(-1, c["width"]) * last["step"].view(-1, 1) / 2 ** convert.points(MadeUp(c))[-1][1]


def alone(c, released, folder):
    packed, texts = (by_request(c, x, folder) for x in (run(c, folder)[1], released["input"]))
    c = c | {"packed": False, "rows": 0, "positions": c["longest"], "slots": -(-len(texts) // c["cards"])}
    x = torch.zeros(c["cards"] * c["slots"], c["positions"], c["width"])
    for row, text in zip(x, texts):
        row[: len(text)] = text
    convert.write(folder / "input/lines", "embedding", convert.turn(x) * 2**EMBEDDING)
    same = [torch.equal(a, b[: len(a)]) for a, b in zip(packed, by_request(c, run(c, folder)[1], folder))]
    print(f"{sum(same)} of {len(same)} texts, of {[len(a) for a in packed]} rows, get the same stream alone.")
    return all(same)


def far(c, released, folder):
    n, order = c["linked"], torch.tensor(counted(c["cards"], c["linked"])).flatten().argsort()
    dealt, x = run(c, folder)[1].view(len(order), -1, c["width"])[order], released["input"][order]
    true = convert.turn(released.stream(x.view(-1, n * c["positions"], c["width"]))).view_as(dealt)
    convert.write(folder / "input/lines", "embedding", convert.turn(x) * 2**EMBEDDING)
    whole = {"cards": 1, "slots": len(order) // n, "positions": n * c["positions"], "linked": 0}
    with alike(c):
        plain = run(c | whole, folder)[1].view_as(dealt)
    same = torch.equal(dealt, plain)
    print("Dealt chunks get", "the same" if same else "another", "stream. Off by", *(float((a - true).norm() / true.norm()) for a in (dealt, plain)))
    return same


def unique(c, *_):
    from plan.unique import check_tables

    F = (FarSuper if c.get("linked") else Super)(c, plan=False).F
    F.tables = [
        t for t in F.tables if not t.name.endswith("/marks")
    ]  # Its one-hots span entries, and the tool takes one at a time.
    return not print(check_tables(F))


def rules(c, released, folder):
    trace, x = run(c, folder)
    true = convert.turn(
        torch.cat([released.stream(text[None])[0] for text in by_request(c, released["input"], folder)])
    )
    error = ((x - true).norm(dim=1) / true.norm(dim=1)).median()
    faults = list(trace.faults())
    print(f"The median token is off by {error:.5f}.", *faults or ["All rules hold."], sep="\n")
    return not faults and (error < 0.02 or c.get("wild"))


if __name__ == "__main__":
    mode, folder = sys.argv[1], Path(sys.argv[2])
    config = SMALL | settings(sys.argv[3:])
    if config.get("whole"):
        config |= WHOLE | settings(sys.argv[3:])
    if config.get("packed"):
        config = layout.with_rows(config)
    if config.get("whole") or config.get("packed"):
        folder.mkdir(parents=True, exist_ok=True)
        make_requests(config, folder)
    released = MadeUp(config)
    convert.convert(released, folder)
    convert.write(folder / "input/lines", "embedding", convert.turn(released["input"]) * 2**EMBEDDING)
    options = dict(sides=2, together=False, thrifty=True, **RUNNING if config.get("running") else {}) | config.pop(
        "engine", {}
    )
    F = (FarSuper if config.get("linked") else Super)(config, plan=mode == "proof", balance=config.pop("balance", False), **options).F
    if config.get("wild"):
        make_wild(F, folder)
    if mode in ("rules", "alone", "unique", "far"):
        sys.exit(not globals()[mode](config, released, folder))
    if mode == "proof":
        F.finish(folder / "program", setup=folder / "setup")
        print(F.report())
        if config.get("once"):
            Ranges(config | {"packed": False, "rows": 0}, **options).F.finish(folder / "once")
    else:
        F.program.write(folder / "program")
