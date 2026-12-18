# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The families of tests/families.py in one class of the menu: the rules hold, and the logits are close.

python3 tests/broad_families.py [FAMILY ...]
"""

import json
import sys

import numpy as np

import families as T
import menu as toys
from functions.ints import convert, curves, families, widen
from functions.menu import classes, model
from functions.menu.broaden import Broadened
from functions.menu.fill import fill
from functions.menu.rules import Menu
from plan.check import Trace


def main(*names):
    out, convert.Rounder.GRID_BITS, recipe = T.ROOT / "out/broad", 10, T.RECIPE
    rooms = toys.ROOMS | dict(width=768, heads=12, ranked=16, ranks=4, dense=1280)
    c = toys.CLASS | {
        "slots": 1,
        "positions": T.POSITIONS,
        "rooms": rooms,
        "usual": dict.fromkeys(("all", "wide"), rooms),
        "safeguard": None,
    }
    norms = {"outer": {"target": 38_912 << 39, "shift": 39, "eps": 0}, "inner": {"target": 43_008 << 37, "shift": 37}}
    sketch = classes.as_frame(c | {"wide": {"layers": [norms], "limits": widen.LIMITS}}, T.SIZES["hidden_size"])
    router = {
        "bits": recipe.share_bits,
        "sigmoid": curves.sigmoid_curve(2**recipe.router_unit, recipe.share_bits, recipe.sigmoid_gates),
    }
    for family in names or T.FAMILIES:
        made, tokens = T.made_up(family)
        families.write(made, tokens, sketch, own := out / family / "own", recipe)
        settings = json.loads((own / "settings.json").read_text()) | {"sum": recipe.sum, "logit": recipe.logit}
        (own / "settings.json").write_text(json.dumps(settings))
        try:
            (broad := Broadened(settings, c, router)).make_room(own, sketch["limits"], c["positions"])
        except ValueError as reason:
            assert family in T.REFUSED
            print(f"{family}: refused, {reason}", flush=True)
            continue
        parted = broad.parted(own)
        public = classes.blank_wide(
            parted | {"layers": [x | {"router": router, "halves": (x["halves"] * 2)[:2]} for x in parted["layers"]]},
            rooms,
        )
        c["ints"] = c["wide"] = c.get("wide", public) | {"limits": {"score": widen.LIMITS["score"]}}
        F = Menu(c, fill(c, "wide", own, out / family), True, trial=True, plan=False).F
        requests = T.requests_of(tokens, {"words": c["ends"]})
        private, trace = json.loads((out / family / "private.json").read_text())["config"], Trace(F, {})
        trace.run(model.call, out / family, F.program.header["config"] | private | {"request_lines": requests})
        assert not (faults := list(trace.faults())), "\n".join(faults)
        X, lines = (
            trace.leaf(x)
            for x in (
                next(a for a in F.stores if a.name == "head/input"),
                next(w for w in F.commitments if "lines" in w and w.name == "head")["lines"],
            )
        )
        wanted = made(tokens[:, :-1]).logits.flatten(0, 1).numpy()
        logits = (
            X.reshape(len(wanted), -1).astype(float)
            @ lines.reshape(c["ends"]["lines"], -1)[: wanted.shape[1]].T.astype(float)
            / 2 ** settings["unit"]
        )
        print(
            f"{family}: the logits are off by {(off := np.median(np.linalg.norm(logits - wanted, axis=1) / np.linalg.norm(wanted, axis=1))):.2%}",
            flush=True,
        )
        assert off < 0.05


if __name__ == "__main__":
    main(*sys.argv[1:])
