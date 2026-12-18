# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The lines that classes require, on texts (statement/budgets.py), in commit programs and as room in proofs, on the listed shapes and drawn ones."""

import random
import re
import sys
from collections import Counter
from itertools import product
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parent.parent)]
from functions.menu import classes, counts
from statement import budgets, required, sources
from statement.budgets import up

SHAPES = dict(round="class-1k-round", rooms="class-rooms", far="class-far")
GRAINS = dict(d0=512, head0=4, expert0=4, member0=2, query0=4, m0=256, s0=256, wide_head0=2, wide_expert=8)


def unlaid(c, live):
    """The places of proofs that have no room for these live entries."""
    for room in (classes.in_room(c, n) for n in c.get("lengths", [None])):
        for (place, step), terms in counts.pages(room).items():
            (what, along), late = place.split(), step - 1 - c["layers"]
            most = room["pages"][i := along == "spans"][what == "hashed"]
            if what == "prescribed" and late >= 0:
                most = min(most, room["last_pages"][min(late, 2)][i])
            if required.total(terms, live) > (room["far_pages"][int(what[3:])][i] if what.startswith("far") else most):
                yield place, step
    yield from (x for x, terms in counts.tiles(c).items() if required.total(terms, live) << x[1] > dict(c["tiles"][x[0]])[x[1]] * counts.ROW)


def passed(c, live):
    """The commit program's lines hold just if the proofs have room."""
    found = [*required.passed(c, live := lambda name, own=live: own.get(name[5:], 0))]
    assert bool(found) == any(unlaid(c, live)), found
    return found


def drawn(draw, far):
    """A member's sizes, and its live entries for each way to part the neurons."""
    family, pick = draw.choice(["ints", "super", *["wide"] * (not far)]), lambda n: min(draw.randint(1, n), draw.randint(1, n))
    w, kv, q, e, r, t, groups, o, s = pick(10), pick(8), pick(8), pick(16), pick(32), pick(24), 8 if far else pick(8), pick(8), pick(32)
    live, layers = {f"start/{family}/family": 1, "head_byte": 3 if family == "super" else 1, "d0": w}, []
    forms = [(draw.random() < 0.5, draw.random() < 0.4, draw.choice([8, 32, 64, 66, 96, 128, 132, 192]), pick(8), *draw.choices((0, 1), k=4)) for _ in range(3)]
    for i in range(pick(48) if draw.random() < 0.5 else 48 - draw.randrange(3)):
        (routed, causal, u, k, a, b, c, d), at = draw.choice(forms), f"layer{i}/{family}/"
        if family == "ints":
            x = dict(heads=4 * kv * q, kv=4 * kv, causal=causal, dense=128 * u) | dict(experts=32 * e, top=1, hidden=128 * r) if routed else dict(heads=4 * kv * q, kv=4 * kv, causal=causal, dense=128 * u)
            live |= {"head0": kv, "query": q, "expert0": e, "routed0_groups": r, at + "block": 1, at + ("experts" if routed else "plain"): 1, at + "far": causal}
        elif family == "wide":
            x = dict(heads=4 * q, kv=4 * q, dense=128 * u, qk=a + b, o=c, down=d) | (dict(experts=8 * e, top=k, hidden=128 * r) if routed else {})
            live |= {"wide_head0": q, "wide_expert": e, "wide_group": r, at + "block": 1, at + ("experts" if routed else "plain"): 1, at + "chosen": k * routed}
            live |= {at + key: y for key, y in zip(("q", "k", "o", "down"), (a, b, c, d))}
        else:
            x = dict(scan=2 * o * groups, groups=groups, wide=b) if a else {}
            x |= dict(experts=32 * e, top=t, hidden=256 * r, dense=256 * s, bytes=2 + c) if routed else dict(heads=4 * q * kv, kv=kv, causal=1)
            live |= {"group": groups, "member0": o, "key_head": kv, "query0": q, "expert": 4 * e, "pick": t, "m0": r, "s0_groups": s, "s0": 1, at + "layer": 1}
            live |= {at + "state_space": 1, at + ("wide" if b else "narrow"): 1} if a else {at + "through": 1}
            live |= {at + "experts": 1, at + ("three_bytes" if c else "two_bytes"): 1, f"layer{i}/bytes": 2 + c} if routed else {at + "attention": 1}
        layers.append(Counter(x))
    ways = []
    best = lambda ways: {ways[0], min(ways, key=lambda x: x[0] * (1 + 2 * up(x[1], 32)))}
    for way in product(*(best(budgets.parted(128 * x[2])) for x in forms for _ in "ab")):  # one for each form, in even and odd layers
        own = {(128 * x[2], i % 2): y for i, (x, y) in enumerate(zip((x for x in forms for _ in "ab"), way))}
        names = ((f"layer{i}/" + "wide/" * (family == "wide") + "dense", own.get((x["dense"], i % 2), (0, 0))) for i, x in enumerate(layers))
        ways.append(live | {name + end: n for name, y in names for end, n in zip(("", "_groups"), y)})
    return dict(ints="int_transformer", super="int_hybrid", wide="int_general")[family], 512 * w, layers, ways[: 1 if family == "super" else None]


def alike(name, text):
    draw, public, lines, seen = random.Random(0), classes.listed(name), sources.example(text).requires, Counter()
    for _ in range(250):
        *own, ways = drawn(draw, name == "far")
        new, kept = [*budgets.passed(*own, 48, lines)], min(([*passed(public, x)] for x in ways), key=len)
        assert bool(new) == bool(kept), (own, new, kept)
        seen[own[0], not new] += 1
        terms = required.costs(tuple(public["families"]), 48, n := classes.farthest(public)).items()
        assert +budgets.costs(*own, 48, *required.weights(n)) == +Counter({x: required.total(y, lambda m: ways[0].get(m[5:], 0)) for x, y in terms if x[0] in "ACRG"})
    assert min(seen.values()) > 9, seen


def live_in(line):
    found = {}
    for layer, name, n in re.findall(r"(\d+):([\w/]+)=?(\d*)", line):
        n = int(n or 1) // (GRAINS.get(name, 1) if n else 1)
        name = name + "_groups" if name in ("routed0", "s0") else name
        found[f"layer{int(layer) - 1}/{name}" if int(layer) else "start/" * ("/" in name) + name] = n
    return found


if __name__ == "__main__":
    for name, file in SHAPES.items():
        public = classes.listed(name)
        for line in (classes.FOLDER / f"{file}.shapes").read_text().splitlines():
            assert not (why := [*passed(public, live_in(line))]), why
    rooms, lines = classes.listed("rooms"), (classes.FOLDER / "class-1k-round.shapes").read_text().splitlines()
    assert sum(not [*passed(rooms, live_in(line))] for line in lines) == 46
    print("All listed shapes keep the budgets, and 46 of round's 48 those of rooms.")
    [*map(alike, SHAPES, ("hidden", "hidden-8K", "hidden-128K"))]
    print("The required lines agree.")
