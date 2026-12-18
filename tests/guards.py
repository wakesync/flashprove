# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Constraints give settings under which programs tell their bits in order, or are refused.

PYTHONPATH=. python3 tests/guards.py
"""

import re
from contextlib import suppress
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import numpy as np

from functions.ends import spelled
from functions.ends.shape import named_bits
from functions.ends.stated import Stated
from functions.ints.settings import save
from functions.padding import Filler
from statement import guards, spec, turns


def read(items):
    text = f"constraints C {{ {items} }}".replace("TOKENS", f"tokenizer = file(0x{'ab' * 32})")
    return spec.whole(Path("examples/fastest.model").read_text() + text)


def planned(pools, window, question, clear, patterns, **more):
    """The names of the bits."""
    guard = SimpleNamespace(
        pools=pools,
        window=window,
        length=question,
        clear=clear,
        patterns=patterns,
        layers=48,
        last=49,
        ends=SimpleNamespace(rows=1024, length=1024, vocabulary=4000, used=4000),
    )
    own = Stated(guard, patterns, more)
    bits = named_bits(f"pools {' '.join(pools)}, window {window}, patterns {patterns}" + own.named())
    assert len(bits) == own.told
    return bits


RULE = re.search(r"score = .*?any]\)", Path("examples/fastest.constraints").read_text(), re.S)[0]
A = """a = Probe(at = final, pool = mean, threshold = 5)  b = Regex(private(id = 0, states = 64), on = reply)
    c = Regex("x", on = prompt)  s = Saturation  flag = a or b or not c  TOKENS"""
for items, shown, names in [("", "", "z"), ("s = Saturation", "s, ", "s z"), (A, "flag, c, ", "c policy z"), (A, "s, ", "s z")]:
    assert not all(holds for holds, _ in guards.offered(read(f"{items} {RULE} reveal = [{shown}score]")))
    given = read(f"z = Piece {items} {RULE} reveal = [z, {shown}score]")
    assert all(holds for holds, _ in guards.offered(given))
    assert planned(**(own := guards.settings(given))) == names.split() == guards.revealed(given)
assert own["expressions"] == [None, "x"] and own["unasked"] and "policy" not in own
for items in A.replace("id = 0", "id = 1") + RULE, f"s = Piece  t = Piece {RULE}", f"policy = Piece  s = Saturation {RULE}", A:
    assert not all(holds or "revealed" in why for holds, why in guards.offered(read(f"{items} reveal = [s{', score' * (RULE in items)}]"))), items
for x in "Probe(at = final, pool = after_question, threshold = 5)", "Classifier(prompt_length = 4, expect = 9)":
    with suppress(AssertionError):
        raise SystemExit(guards.settings(read(f"x = {x} {RULE} reveal = [x, score]")))
with suppress(AssertionError):
    raise SystemExit(turns.read(dict(base=9, scaling=dict.fromkeys(turns.KEYS["llama3"].split(), 2) | dict(kind="llama3", low_frequency="1"))))

with TemporaryDirectory() as name:  # A frame's further tokens get the steps of control tokens.
    steps = partial(
        spelled.steps,
        ["ab", "7.?9", "a$", "\\b7\\m"],
        [True, False] * 2,
        spelled.written({i: b"%x" % i for i in range(6, 200)}),
    )
    for file, x in (
        ("embedding/lines", np.zeros(8192)),
        ("head/lines", np.zeros(8192)),
        ("safeguard/steps", steps(256)[0]),
    ):
        save(Path(name, file), x, 1)
    Filler(name, f"{name}/frame").ends(dict(lines=512, vocabulary=512, start=511), 32, 32, 256, 200, [], 5)
    assert Path(name, "frame/safeguard/steps").read_bytes() == steps(512)[0].tobytes()
print("ok")
