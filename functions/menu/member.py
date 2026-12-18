# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes a converted model a member of a class, or says why it can't be one.

    python3 -m functions.menu.member CLASS CONVERTED FOLDER [fill|bounds]

fills FOLDER for the prover, and tests the bounds. A last word picks one of the two. FOLDER/spec then has the member's text, with sizes alone and with all numbers. run/member.py goes the whole way from a checkpoint.
"""

import json
import re
import sys
from math import isqrt
from pathlib import Path

import numpy as np

from own import begun
from functions.ints.settings import GATE_SCALES
from functions.menu import classes
from functions.menu.fill import fill
from functions.menu.held import Held
from functions.menu.look import Misfit, check_budgets
from functions.menu.narrowed import Narrowed, among_weights, entries
from functions.menu.takes import BOOSTS
from statement import fitted
from statement.values import changed, kind, mapped
from statement.views import items, reading, views


def family_in(converted):
    if (path := Path(converted, "member.json")).exists():
        return json.loads(path.read_text())["family"]
    if not (path := Path(converted, "settings.json")).exists():
        return "gained" if Path(converted, "config.json").exists() else "super"
    return "wide" if any("more" in layer for layer in json.loads(path.read_text())["layers"]) else "ints"


def check_limits(family):
    """The class fixes the widths of tables."""
    for name, need in getattr(family, "needs", {}).items():
        if need > (limit := family.limits.get(name, need)):
            raise Misfit(f"its values need {need} for {name}, and the class allows {limit}")


def check_cards(settings, model, folder):
    """Weights that the programs take, and the cards don't (spec/TAKEN.md, section 4)."""
    if "join" in settings and any(x["q"].get("boost", 1) not in BOOSTS for x in model.get("settings", {}).get("layers", ())):
        print("The exact writer doesn't serve this member: past 8K it takes a score_scale that is a power of two up to 2048.", file=sys.stderr)
    for key, digits, low, high in ("grade", 1, 0, 16), ("shared_down", 2, -1919, 1919):
        for path in folder.glob(f"layer*/super/{key}"):
            x = [1, 256][:digits] @ np.fromfile(path, np.int8).reshape(digits, -1).astype(np.int16)
            if x.min() < low or x.max() > high:
                raise Misfit(f"{path.parent.parent.name}: the GPU prover takes {key} from {low} to {high}")


class Read(Held):
    def schedule(self):
        self.ends()
        self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
        self.narrowed = Narrowed(self, [self.layer(i) for i in range(self.settings["layers"])])

    def field(self, lever, word, idle):
        own, (place, _, key) = self.narrowed, word.place.rpartition("/")
        if lever == "tokens":
            return n if (n := self.model["ends"]["used"]) < word.range[1] else "all"
        if lever == "window":
            n = next((n for n in range(word.range[0], word.range[1] + 1) if own.value(f"{word.place}@{n}")), 0)
            return ("node", "window", (("length", n),)) if n else "causal"
        if place == "model/ints" or not self.shows:
            return idle
        if lever == "hot":
            return int(own.runs(word.place)[0].data.argmax())
        if "wide" in place and re.match("routed_|bias|bonus|lift|by_sigmoid|rule", key) and not own.value(f"mask/{place}/experts"):
            return idle
        x = entries(Path(self.folder, word.place)) if among_weights(word.place) else own.numbers(word)
        if word.row is None:
            return int(x[0])
        x = (GATE_SCALES // (x + 1) if key.endswith("times") else x).reshape(-1, *(n or isqrt(len(x)) for n in word.row))
        return items(x[: len(x) - (key == "rule")].tolist())

    def text(self, numbers):
        def shared(x):
            if kind(x) != "once":
                return x
            if x[1] == "angles":
                if "turn" in (rotary := self.model["settings"]["rotary"]):
                    return changed(x[2], rotation=items([*map(list, zip(*[iter(rotary["turn"])] * 2))]), amplitude=items(rotary["first"]))
                return changed(x[2], theta=fitted.decimal(rotary["theta"]), rotation="none", amplitude=rotary["amplitude"])
            return variables.update({"own_" + x[1]: x[2]}) or ("var", "own_" + x[1])

        self.shows, variables = numbers, {}
        own = reading(views(self.settings)[self.model["family"]], self.narrowed.value, self.field)
        return fitted.printed(mapped(shared, own), "Member", variables, self.requires)


def read(settings, model, folder):
    own = Read({key: x for key, x in settings.items() if key != "pattern"}, model, folder)
    due = re.findall("require .*", settings.get("pattern", "")) * ("join" in settings)  # Past a chunk a text has the budgets.
    own.requires = [x for x in due if model["family"] == "ints" or "causal_layer" not in x]
    return own


def written(settings, model, folder, numbers=True):
    """The text of a filled member and its files. Without numbers, those that are fitted to the weights stay private."""
    return read(settings, model, folder).text(numbers)


def join(settings, converted, folder, only=None):
    """Returns the family."""
    only == "fill" or print(
        "This works out the bounds of the one-time proof on the CPUs: 5 minutes on 12 cores, and longer with large experts.",
        flush=True,
    )
    try:
        family = family_in(converted)
        only == "bounds" or fill(settings, family, converted, folder)
        if only != "fill":
            check_budgets(settings, model := json.loads((folder / "model.json").read_text()))
            Path(converted, "member.json").exists() and check_cards(settings, model, folder)
            check_limits(Held(settings, model, folder).measured)
            if family != "gained":
                own = read(settings, model, folder)
                [fitted.write(folder / "spec" / name, *own.text(name == "numbers")) for name in ("sizes", "numbers")]
    except AssertionError as reason:
        raise Misfit(reason)
    return family


if __name__ == "__main__":
    if sys.argv[4:] not in ([], ["fill"], ["bounds"]) or len(sys.argv) < 4:
        sys.exit(__doc__)
    try:
        family = join(classes.listed(sys.argv[1]), sys.argv[2], begun(Path(sys.argv[3])), *sys.argv[4:])
        "fill" in sys.argv[4:] or print("It fits, in the family", family)
    except Misfit as reason:
        sys.exit(f"It doesn't fit: {reason}")
