# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Settings with a list of another length, a further key or a key less are refused."""

import copy
import sys
from pathlib import Path

sys.path[:0] = str(Path(__file__).resolve().parent.parent), str(Path(__file__).resolve().parent)
import ints
from functions.ints import schema
from functions.ints.cells import served

FREE = "layers groups gates line stops warmth weights".split()  # lists of any length


def places(x, *path):
    for key, y in x.items() if isinstance(x, dict) else enumerate(x[:1]) if isinstance(x, list) else ():
        yield *path, key
        yield from places(y, *path, key) if key not in ("gates", "forms") else ()


def refuses(check, settings):
    check(settings, True)
    for *path, key in places(settings):
        x = wrong = copy.deepcopy(settings)
        for step in path:
            x = x[step]
        if isinstance(x[key], list) and key not in FREE:
            x[key] += x[key][-1:]
        elif isinstance(x[key], dict):
            x[key]["spread"] = 1
        else:
            x[key] = [x[key]]
        try:
            check(wrong, True)
        except (ValueError, TypeError):
            continue
        sys.exit(f"{path} {key} isn't tested")


if __name__ == "__main__":
    plain = ints.made_up_settings(ints.SIZES["small"][0], 2)
    for settings in plain, plain | {"layers": plain["layers"][1:]}, served(plain, "unsigned", "longer", "joined"):
        refuses(schema.check, settings)
    print("ok")
