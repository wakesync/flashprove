# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up models of the family "wide", for tests/menu.py: a Llama 4, and one that has each kind on in some layer."""

import os

import numpy as np

import ints
from functions.ints import wide
from functions.ints.settings import HEAD, SHARE_SHIFT, SHARE_UNIT, save, weight_digits
from functions.menu import classes
from functions.menu.broaden import Broadened

ROOMS = dict(heads=12, ranked=16, ranks=4)
MODELS = {
    "plainer": (dict(width=384, queries=2, key_heads=4, dense=512, neurons=256, experts=8), "DRD"),
    "broader": (dict(width=192, queries=1, key_heads=6, dense=640, neurons=128, experts=7), "RRRD"),
    "medium-wide": (dict(width=2560, queries=1, key_heads=22, dense=1280, neurons=768, experts=31), "RRRD"),
}
if os.environ.get("TINY"):
    MODELS |= {
        "plainer": (dict(width=192, queries=1, key_heads=4, dense=256, neurons=128, experts=8), "DRD"),
        "broader": (dict(width=192, queries=1, key_heads=6, dense=256, neurons=128, experts=7), "RRRD"),
    }
    MODELS["front"] = MODELS["broader"][0], "RR"
    ROOMS = dict(heads=8, ranked=8, ranks=4)
FIRST = ints.refine(ints.made_up_settings(MODELS["plainer"][0], 2))


def settings_of(name, most=4):
    """With fewer layers, the last ones."""
    settings = all_layers(name)
    return settings | {"layers": settings["layers"][-most:]}


def all_layers(name):
    (shape, layers), draw = MODELS[name], np.random.default_rng(3)
    settings = ints.refine(ints.made_up_settings(shape, 2))
    dense, routed = settings["layers"]
    louder = 4 if name.startswith("medium") else 1
    for layer, first in zip(settings["layers"], FIRST["layers"]):
        for key in "inner", "outer":
            layer[key]["target"] = first[key]["target"] * louder
    settings["start"]["target"] = FIRST["start"]["target"] * louder
    for key in "qk":
        dense[key] = dense[key] | {"shift": 21 + ("FAR" in os.environ)}
    routed = dense | {"router": FIRST["layers"][1]["router"], "halves": routed["halves"], "keep": routed["keep"]}
    settings["layers"] = [routed if kind == "R" else dense for kind in layers]
    if name == "plainer":
        return settings
    heads, experts, one = shape["key_heads"], shape["experts"], 1 << SHARE_SHIFT - SHARE_UNIT + 6

    def head_norms(n):
        return {
            key: {
                "eps": n << 34,
                "target": round(n**0.5 * 2**33),
                "weights": draw.integers(2**10, 2**12, heads * HEAD).tolist(),
            }
            for key in "qk"
        }

    def router(chosen, **rule):
        return {
            "chosen": chosen,
            "lift": wide.LIFT,
            "bias": (wide.LIFT + draw.integers(-(2**24), 2**24, experts)).tolist(),
        } | rule

    more = [
        router(3, mix=[0, 0, 1], total=[0, one // 2, one // 2])
        | {"norms": head_norms(2), "together": 2, "joined": True, "frequencies": draw.random(HEAD).tolist()},
        router(2, mix=[0, 1, 0], total=[one, 0, one], by_sigmoid=1, bonus=draw.integers(300, size=experts).tolist())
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


def write(name, folder, c):
    ints.random = np.random.default_rng(4)
    ints.write_weights(folder, settings := settings_of(name, c["layers"]), c["cards"] * c["slots"], c["positions"])
    shape, cut = settings["shape"], len(MODELS[name][1]) - len(settings["layers"])
    for i, key, inputs in [
        (1, "o", shape["key_heads"] * HEAD),
        (3, "o", shape["key_heads"] * HEAD),
        (3, "down", shape["dense"]),
    ] * (name != "plainer"):
        cut <= i < len(MODELS[name][1]) and save(
            folder / f"layer{i - cut}/second_{key}",
            ints.random.integers(-99, 99, (shape["width"], inputs)),
            weight_digits(f"second_{key}"),
        )
    return settings


def with_family(c, names, folder):
    """The class with the limits that these need."""
    c, models = c | {"rooms": ROOMS | c["rooms"], "usual": c["usual"] | {"wide": ROOMS | c["rooms"]}}, []
    for name in names:
        made = Broadened(classes.finer(c, write(name, folder / name / "own", c)), c, FIRST["layers"][1]["router"])
        made.make_room(
            folder / name / "own", dict.fromkeys(("first/score", "routed/score"), 2**34 - 256), c["positions"]
        )
        models.append({"family": "wide", "settings": made.parted(folder / name / "own")} | classes.NO_ENDS)
    c = classes.made(c, *models)
    c["wide"]["limits"]["score"] = 2**34 - 256
    for family in "ints", "wide":  # They may share their neurons.
        c[family]["limits"] |= {key: 2**25 - 256 for key in ("reach", "routed_reach")}
    return classes.made_again(c, *models)
