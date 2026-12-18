# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A true conversion of a made-up model meets the bar of functions/menu/score.py, and misses it against models that differ.

python3 tests/menu_score.py
"""

import json
import sys
from copy import deepcopy

sys.path.append(__file__.rpartition("tests")[0] or ".")
import own  # ahead of torch
import torch
import families as T
import menu as toys
from functions.ints import convert, curves, families, widen
from functions.menu import classes, score
from functions.menu.broaden import Broadened
from functions.menu.fill import SUPER_START, fill


def filled(family, **more):
    """As in tests/broad_families.py, with a class made from the model."""
    out, convert.Rounder.GRID_BITS, r = T.ROOT / "out/menu-score" / family, 10, T.RECIPE
    rooms = toys.ROOMS | dict(width=768, heads=12, ranked=16, ranks=4, dense=1280)
    c = toys.CLASS | {
        "positions": T.POSITIONS,
        "rooms": rooms,
        "usual": dict.fromkeys(("all", "wide"), rooms),
        "safeguard": None,
    }
    norms = {"outer": {"target": 38_912 << 39, "shift": 39, "eps": 0}, "inner": {"target": 43_008 << 37, "shift": 37}}
    sketch = classes.as_frame(c | {"wide": {"layers": [norms], "limits": widen.LIMITS}}, T.SIZES["hidden_size"])
    router = {"bits": r.share_bits, "sigmoid": curves.sigmoid_curve(2**r.router_unit, r.share_bits, r.sigmoid_gates)}
    made, tokens = T.made_up(family, **more)
    families.write(made, tokens, sketch, own := out / "own", r)
    settings = json.loads((own / "settings.json").read_text()) | {"sum": r.sum, "logit": r.logit}
    (own / "settings.json").write_text(json.dumps(settings))
    (broad := Broadened(settings, c, router)).make_room(own, sketch["limits"], c["positions"])
    parted = broad.parted(own)
    public = classes.blank_wide(
        parted | {"layers": [x | {"router": router, "halves": (x["halves"] * 2)[:2]} for x in parted["layers"]]}, rooms
    )
    c["ints"] = c["wide"] = public | {"limits": {"score": widen.LIMITS["score"]}}
    fill(c, "wide", own, out)
    return c, made, tokens, out


def changed(made, **more):
    config = deepcopy(made.config)
    vars(config).update(more)
    (other := type(made)(config)).load_state_dict(made.state_dict())
    return other


def main():
    c, made, tokens, folder = filled("mistral", num_attention_heads=6, head_dim=64)
    more = torch.cat([tokens[:, :1], torch.randint(3, 1000, (len(tokens), 40))], 1)
    rows = {"own": tokens[:, :-1].tolist(), "random": more.tolist()}
    print(score.told(figures := score.score(c, made, folder, rows)))
    assert not score.misses(figures)
    logits, row = made(tokens[:1, :30]).logits[0, -1], tokens[0, :30].tolist()
    cleared = score.score(
        c, made, folder, {"own": rows["own"], "asked": [row + [int(logits.argmin())], row + [int(logits.argmax())]]}
    )["cleared"]
    assert cleared == [False, True], cleared
    layers = (swapped := deepcopy(made)).model.layers
    layers[0], layers[1] = layers[1], layers[0]
    for name, other in (
        ("theta", changed(made, rope_theta=100.0)),
        ("window", changed(made, sliding_window=None)),
        ("layers", swapped),
    ):
        print(name, (said := score.told(score.score(c, other, folder, rows))).splitlines()[-1])
        assert "TOO FAR" in said
    for family in "granite", "olmoe":  # a scale on the logits, and experts
        c, made, tokens, folder = filled(family)
        assert not score.misses(score.score(c, made, folder, {"own": tokens[:, :-1].tolist()}))
    c = classes.made(
        toys.CLASS,
        *(
            {"family": "ints", "settings": toys.settings_of(name), "ends": {"used": 1248, "stops": [7]}}
            for name in toys.INTS
        ),
    )
    c |= {"rooms": c["rooms"] | {"parts": 4}, "usual": c["usual"] | {"gained": c["usual"]["ints"] | {"parts": 2}}}
    hybrid = toys.quick.MadeUp(toys.quick.SMALL | toys.SUPERS["super"] | {"ends": {"lines": 1024}})
    for name, made, start in ("super", hybrid, SUPER_START), (
        "near",
        toys.gained.MadeUp(**toys.gained.MODELS["near"]),
        2,
    ):
        toys.write(c, name, folder := T.ROOT / "out/menu-score" / name)
        rows = {"random": [[start, *x] for x in torch.randint(11, 1000, (2, 60)).tolist()]}
        print(score.told(figures := score.score(c, made, folder, rows)))
        assert figures["all"]["function"][1] < 0.02
        rooms = c | {"lengths": {str(n): {"positions": n} for n in (64, 128)}}  # All rooms have one function.
        assert name != "super" or all(score.score(classes.in_room(rooms, n), made, folder, rows) == figures for n in (64, 128))
    print("ok")


if __name__ == "__main__":
    main()
