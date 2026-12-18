# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class's name changes with each family's formats, codes and curves. Commit keys name these by the generator's number."""

from hashlib import blake2b
from pathlib import Path

import record
from functions.gained import format as gained
from functions.ints import settings, wide
from functions.menu import classes
from functions.menu.rules import Menu, engine
from functions.super import format as quick
from functions.versions import GENERATOR, VERSIONS

every = {"usual": dict.fromkeys(("ints", "super", "gained", "wide"))}
known = classes.formats(every)
for family, numbers in [
    ("ints", settings.TWO.constant),
    ("super", quick.CODE.constant),
    ("super", quick.BRAID.matrix[0]),
    ("super", quick.CURVES["fall"]["fine"]),
    ("gained", gained.CAP.curve["starts"]),
    ("gained", gained.OUTER_CODE.slope),
    ("wide", wide.REACH),
    ("wide", settings.THREE.constant),
]:
    if isinstance(numbers, tuple):
        wide.REACH = numbers = list(numbers)
    numbers[0] += 1
    assert classes.formats(every)[family] != known[family], family
    numbers[0] -= 1
for family, own, key in ("super", quick.WEIGHTS, "o"), ("gained", gained.WEIGHTS, "down"):
    own[key] = (old := own[key])._replace(bound=old.bound + 1)
    assert classes.formats(every)[family] != known[family], key
    own[key] = old
assert classes.formats(every) == known
own = classes.listed("round")
named = Menu(
    own, next(classes.samples(own)), steps=False, **engine(False) | own.pop("engine") | {"index_lines": ()}
).F.program.header["model"]
assert named.endswith(", rules ints 1 super 2 wide 1"), named
assert (record.tagged(repr(known).encode())[:16] == "e3f63391eb545316") == (GENERATOR == 1), "the generator's number rises with the formats"
assert record.chunked({"function": "menu", "frame": "far", "positions": 8192}) and not record.chunked({"function": "menu", "frame": "rooms"})
for path, words in ("verifier/src/main.rs", "scores as usize) == 1"), ("client/src/road/main.rs", '"score 1 "'):
    assert (words in Path(path).read_text()) == (VERSIONS["score"] == 1), f"{path} takes another score"
assert f"generator {GENERATOR}," in Path("client/src/road/main.rs").read_text()
tied = "score 1 safeguard 2 ints 1 super 2 wide 1 exact 1 hybrid 3 far 1 joined 2 finer 1 dealt 3".split()
assert ('f"spec 3\\n' in Path("statement/spec.py").read_text()) == all(VERSIONS[x] == int(n) for x, n in zip(tied[::2], tied[1::2])), "the tag of specs rises with the rules"
words = " ".join(x.split("#")[0] for x in open("statement/catalog.txt")).split()
assert blake2b(" ".join(words).encode()).hexdigest()[:16] == "eff55f9ce81f0e54", "the tag of specs rises if words or defaults change their meaning"
print("ok")
