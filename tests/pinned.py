# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The commands' options pick the texts of each plan in plan/pinned.py, and plans of one model have one commit key at all lengths. The rule has bars for each."""

import re
from argparse import Namespace

from plan.pinned import PINS
from run import examples, further, kit, rooms
from statement import keys, specified

frames = {}
for name in filter(PINS.get, examples.plans()):
    assert examples.name_of(texts := specified.texts(*examples.listed(name))) == name
    frames.setdefault(texts["model"], set()).add(keys.states(texts)["model"])
    assert " ".join(keys.digest(texts[x]) for x in ("model", "prove") if x in texts) + " #" in rooms.TIES.with_name("edges.txt").read_text(), name
    version, *words = re.split("(?<!hidden)-|-(?!bf16)", name)
    some = {"4K": "to1K,to2K,to4K", "8K": "all", "128K": "128K", "256K": "256K"}
    o = Namespace(classifier=96 * ("classifier" in words), judges=None, judge=None)
    if version == "long":
        assert rooms.specs(rooms.offered()) == texts
    elif "quiet" not in words:  # It has no option.
        own = kit.offered(version, "packed" in words, next(filter(None, map(some.get, words)), None), "alone" in words, o.classifier)
        assert specified.texts(*further.worded(*own, o, None)[:2]) == texts, name
assert {*map(len, frames.values())} == {1}
print("ok")
