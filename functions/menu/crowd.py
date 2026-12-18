# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The shapes of some members, as Lean's check of hiding reads them: a line a shape, of words LAYER:KIND and LAYER:AXIS=ENTRIES.

    python3 -m functions.menu.crowd CLASS FOLDER ...

A FOLDER has a member's model.json, or a checkpoint's config.json. A file in its place is a member's spec. If a spec narrows the class, its words follow as LAYER#VALUE#NAME, models of
other sizes are left out, and --least in place of folders gives a small member.
"""

import json
import re
import sys
from pathlib import Path

import numpy as np

from functions.ints.known import hollow
from functions.menu import classes, sample
from functions.menu.least import least, words_of
from functions.menu.look import look, sketch
from functions.menu.rules import Menu
from plan.rooms import Mask
from statement import derive, members, narrow, spec, specified
from statement.views import in_parts

GROUPS = "gates grain half_silu farthest curve peaks".split()


def of_spec(settings, path):
    """A model in the sizes of a member's text."""
    s = specified.load(path, member=True)
    s = members.converted(s, spec.read(settings["pattern"])._replace(files=settings["files"]))[0] if members.is_source(s) else s
    return (least(settings | derive.narrowing(s)) or sys.exit(f"the class serves no model like {path}"))[0]


def member(settings, folder):
    if Path(folder).is_file():
        return of_spec(settings, folder)
    if (path := Path(folder, "model.json")).exists():
        return json.loads(path.read_text())
    family, frame = look(settings, folder)
    return (frame or {}).get("member") or (
        sketch(settings, hollow(folder, classes.context(settings)), frame)
        if frame
        else next(x for x in classes.served(settings) if x["family"] == family)
    )


def line(settings, model):
    grains = dict(
        d0=settings["channels"],
        head0=4,
        expert0=4,
        member0=2,
        query0=4,
        m0=settings.get("grain", 256),
        s0=256,
        wide_head0=2,
        wide_expert=settings["cards"],
    )
    Mask.made.clear()
    menu, words = Menu(classes.uncut(settings), model, trial=True, plan=False, steps=False), []
    for mask in (mask for mask in Mask.made.values() if mask.live and not mask.unit):
        layer, name = re.fullmatch(r"(?:start/|layer(\d+)/)?(.*?)", re.sub("0_groups$", "0", mask.name)).groups()
        words.append(
            (int(layer or -1) + 1, name if mask.name in menu.switches else f"{name}={mask.live * grains.get(name, 1)}")
        )
    words += [(i + 1, "all/identity") for i in range(menu.sizes["layers"], settings["layers"])]
    return " ".join(f"{layer}:{word}" for layer, word in sorted(words, key=lambda x: ("=" in x[1], x)))


def further(settings, model, known):
    """A spec's words, and those that suit its public numbers, as LAYER#VALUE#NAME. A table repeats over its rooms. The masks are the model's."""
    if narrow.is_loose(settings):
        return ""
    found, own = {name: x for name, x in known.items() if type(x) is int}, sample.words(settings, model, known)
    found |= {name: x for name, x in own.items() if name not in own.pins and not re.match("model/(ints|wide)/(?!last)", name)}

    def told(name, x):
        place, family, key = re.fullmatch(r"(\w+)/(ints/|wide/|)(.*)", name).groups()
        layer = int(place[5:]) + 1 if place.startswith("layer") else 0
        if not np.ndim(x):
            return f" {layer}#{x}#{name.replace('start/', 'layer/')}"
        return f" {layer}#{','.join(map(str, table(place, family, key, x)))}#{family.replace('ints/', '')}words/{key}"

    def table(place, family, key, x):
        if len({*x.flat}) == 1:
            return [x.flat[0]] * 2
        if key in GROUPS:
            masks = [Mask.made["mask/" + y] for y in in_parts(settings, f"{place}/{family}dense".replace("ints/", ""), "dense", 128)]
            x = np.pad(x.reshape([m.live for m in masks]), [(0, m.room - m.live) for m in masks])
        return (np.pad(x, (0, settings["rooms"]["heads"] - len(x))) if key.endswith("together") else x).flat

    return "".join(told(name, x) for name, x in found.items() if "@" not in name and (np.any(x) or not name.startswith(narrow.TOP)))


def least_line(settings):
    """That of a small member of a class that a spec narrows, or None."""
    if (found := least(settings)) and (why := sample.fault(settings, *found)):
        raise spec.Error(f"no member has these public numbers: {why}")
    return found and line(settings, found[0]) + further(settings, *found)


def whole(settings, model):
    """Nothing for a model outside the spec."""
    own = line(settings, model)
    return own if "pattern" not in settings else (words := words_of(settings, model)) is not None and own + further(settings, model, words)


if __name__ == "__main__":
    own = classes.listed(sys.argv[1])
    if sys.argv[2:] == ["--least"]:
        sys.exit(print(least_line(own) or sys.exit("no member was found")))
    print(*dict.fromkeys(filter(None, (whole(own, member(own, folder)) for folder in sys.argv[2:]))), sep="\n")
