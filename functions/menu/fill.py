# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Gives converted weights the folder that the menu reads: links to their layers, and the class's ends.

    python3 -m functions.menu.fill CLASS ints|super|gained|wide WEIGHTS FOLDER
"""

import json
import sys
from math import isqrt

import numpy as np

from functions.ends.rules import START, STOPS, VOCABULARY, LINES
from functions.ints.settings import GROUP, HEAD, ONES, head_squares, least_reach, stream_code
from functions.ints.wide import FINER
from functions.ints.worst import find_lines
from functions.menu import classes
from functions.menu.broaden import Broadened
from functions.menu.hybrid import GRAIN
from functions.padding import Filler
from functions.super.branch import START as SUPER_START
from functions.super.rules import EPSILON, LOGIT, own as told


def described(settings, config):
    keys = "width heads groups queries key_heads latent experts chosen neurons shared downs pattern".split()
    return {
        "family": "super",
        "config": {key: config[key] for key in keys}
        | {"neurons": config["neurons"] + -config["neurons"] % settings.get("grain", GRAIN)}
        | {key: config[key] for key, x in dict(epsilon=EPSILON, logit=LOGIT).items() if config.get(key, x) != x},
    }


def with_formats(public, own):
    """What the member leaves out is the frame's."""
    over = lambda a, b: a | {key: over(a[key], x) if type(a.get(key)) is type(x) is dict else x for key, x in b.items()}
    [kind] = public["layers"]
    layers = [over(kind, x) | {"router": kind["router"] if x["halves"][1:] else None, "halves": [*map(over, kind["halves"], x["halves"])]} for x in own["layers"]]
    return {key: x for key, x in over(public, own).items() if key != "limits"} | {"shape": own["shape"], "layers": layers}


def reach_of(s, layer, name, before, grams, first=None):
    """The helper of each head, from the products of its lines under the code's gauge."""
    norm, scale = layer.get("more", {}).get("norms", {}).get(name, {}), layer[name]["scale"]
    if min(norm.get("weights", [0])):
        return [max(max(scale) * norm["target"] // isqrt(min(norm["weights"]) << 2 * FINER) + 1, 2**14)] * len(grams)
    cap = stream_code(s).cap(before, s["shape"]["width"], s["sum"], ONES * ("more" in layer))
    return least_reach(head_squares(grams, -(-s["sum"] ** 2 // cap), scale, first))


def with_helpers(s, folder):
    code = stream_code(s)
    for i, (layer, before) in enumerate(zip(s["layers"], [s["start"], *(x["outer"] for x in s["layers"])])):
        read = lambda key, *shape: np.fromfile(folder / f"layer{i}/{key}", np.int8).reshape(shape)
        longest = 0
        for name in "qkv":
            heads = read(name, -1, HEAD, code.features, s["shape"]["width"])
            grams = np.array([(y := (code.gauge @ w.astype(float)).reshape(HEAD, -1)) @ y.T for w in heads]).astype(np.int64)
            longest = max(longest, int(grams.max()))
            if name != "v":
                layer[name]["reach"] = reach_of(s, layer, name, before, grams, [1, 256, 65536] @ read("first_k", 3, -1) if name == "k" else None)
        if more := layer.get("more"):
            more |= {"dense": GROUP * len(layer["halves"][0]["groups"]), "cap": longest}
            find_lines(layer, s["shape"] | {"block": s["shape"]["neurons"]}, s, layer, folder / f"layer{i}")
    return s | {"least": 1}


def fill(settings, family, weights, folder, config=None):
    filler, config = Filler(weights, folder), config or told(weights)
    if made := (path := filler.weights / "member.json").exists():  # spec/WEIGHTS.md
        model = json.loads(path.read_text())
        words, config, features = model.pop("words"), model.get("config"), 1 + 2 * (family == "super")
        width = (config or model["settings"]["shape"])["width"]
        config and "M" not in config["pattern"] and config.pop("group_epsilon", 0)  # Nothing reads it, but it keeps its range.
        model |= {} if config else {"settings": with_helpers(with_formats(settings[family], model["settings"]), filler.weights)}
    elif family in ("ints", "wide"):
        own = classes.finer(settings, json.loads((filler.weights / "settings.json").read_text()))
        words = {"vocabulary": VOCABULARY, "lines": LINES, "start": START, "stops": STOPS} | own.get("words", {})
        model, width, features = {"family": family, "settings": own}, own["shape"]["width"], 1
        reach = json.loads(path.read_text()) if (path := filler.weights / "reach.json").exists() else {}  # Older folders are Maverick's.
        for key, n in ("context", classes.context(settings)), ("most", classes.reach(settings, family) * ("join" in settings)):
            assert reach.get(key, n) >= n, f"the model's attention changes or ends past {reach[key]} positions, and the class serves {n}"
        if "join" in settings and family == "ints":
            assert reach.get("far", True) is not None, "past a chunk the model isn't a member's function"
            model = classes.with_heat(settings, model, **reach)
        if family == "wide":
            made = Broadened(own, settings, settings["wide"]["layers"][0]["router"])
            made.check_head(filler.weights)
            made.make_room(
                filler.weights,
                dict.fromkeys(("first/score", "routed/score"), settings["wide"]["limits"]["score"]),
                settings["positions"],
            )
            made.pad(filler)
            model["settings"] = made.parted(filler.weights)
    elif family == "gained":
        own = json.loads((filler.weights / "config.json").read_text())
        words, width, features = own.pop("ends"), own["width"], 1
        words["vocabulary"] = min(
            words["vocabulary"], settings["ends"]["start"]
        )  # The class's first token takes the last one's place.
        model = {"family": family, "config": own}
    else:
        words, width, features = {"start": SUPER_START} | config["ends"], config["width"], 3
        model = described(settings, config)
    for file in (
        file for file in filler.weights.glob("layer*/*") if file.is_file() and not file.suffix and (made or family != "wide")
    ):
        key = file.name.removeprefix("finer_")
        name, source = f"{file.parent.name}/{family}/{key}", file.relative_to(filler.weights)
        if family != "super" or key not in ("up", "grade", "down") or config["neurons"] == model["config"]["neurons"]:
            filler.path(name).symlink_to(file)
            continue
        n, room, experts = config["neurons"], model["config"]["neurons"], config["experts"]
        if key == "grade":  # The provers want no grade of 0.
            np.pad(np.fromfile(file, np.int8).reshape(experts, n), [(0, 0), (0, room - n)], constant_values=1).tofile(
                filler.path(name)
            )
        else:
            rest = file.stat().st_size // (experts * n)
            filler.pad(
                name, str(source), *(((experts, x, rest) if key == "up" else (experts, rest, x)) for x in (n, room))
            )
    if words["start"] != settings["ends"]["start"] < words["vocabulary"]:
        sys.exit(f"start_token is the model's own, {words['start']}, or one past its {words['vocabulary']} tokens")
    filler.ends(
        settings["ends"],
        width,
        model.get("settings", {}).get("shape", {"width": width})["width"],
        words["lines"],
        words.get("used", words["vocabulary"]),
        words["stops"],
        words["start"],
        features,
    )
    depth = len(classes.sizes(settings, model := model | {"ends": model.get("ends", {}) | filler.private.pop("ends")})["kinds"])
    filler.safeguard([*range(depth), *[-1] * (settings["layers"] - depth)], width, settings["rooms"]["width"])
    filler.finish()
    if "pattern" in settings:
        from functions.menu.narrowed import small_weights

        model["small"] = small_weights(settings, filler.folder)
    filler.path("model.json").write_text(json.dumps(model))
    return model


if __name__ == "__main__":
    fill(classes.listed(sys.argv[1]), *sys.argv[2:])
