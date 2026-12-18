# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs plan/unique.py and plan/forced.py on a provider's settings, for kit.py. It takes some minutes.

python3 -m functions.ints.outcomes SETTINGS PROGRAM      PROGRAM is one that names these settings
"""

import json
import re
import sys

from functions.ints.small import SmallLlama
from plan.extra import extra
from plan.forced import Forcing
from plan.unique import check_tables


def check(settings, header):
    """Settings that join segments serve short and long requests, so both are tried."""
    config, cards = header["config"], header["cards"]
    length = settings.get("chunk", config["longest"])
    solve(SmallLlama(settings, cards, cards, length, turns=config.get("turns", 0), plan=False).named(), "", header)
    if "chunk" in settings and (long := extra("functions.planes.small")):
        solve(*long.sample(settings, cards, header["toy"]), header)


def solve(F, by_hand, header):
    assert (
        header["form"].split(", ")[:2] == F.program.header["model"].split(", ")[:2]
    ), "the program names other settings"
    print(check_tables(F))
    forcing = Forcing(F)
    for t, name in [(t, name) for t in F.tables for name in t.fields if re.fullmatch(by_hand, f"{t}.{name}")]:
        forcing.pin(t, getattr(t, name).coefs)
    for name in forcing.unforced():
        sys.exit(
            f"NO VERDICT: it isn't shown that {name} has one value. The solver may have run out of time: try again on an idle machine."
        )


if __name__ == "__main__":
    check(json.load(open(sys.argv[1])), json.loads(next(open(sys.argv[2]))))
