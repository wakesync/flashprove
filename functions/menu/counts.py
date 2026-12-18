# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The pages and tiles that a class's members take, by the costs of statement/required.py and by a plan. Both give terms by place."""

import sys
from collections import Counter, defaultdict

from plan.rooms import Mask, is_roomy, parts_of
from plan.tensors import size
from plan.tiles import Tiles
from statement.required import GROUP, costs

ROW = 2**16  # places in a row of tiles
PLACES = dict(A="prescribed tokens", S="prescribed spans", C="hashed tokens", R="hashed spans")
BITS = dict(X=12, Y=10, Z=8)


def pages(c):
    """By place and step, in this room."""
    families = tuple(x for x in c.get("families", c["usual"]) if x not in c.get("without", ()))
    *pieces, _ = c.get("far_pieces", [1])
    found = {("hashed tokens", 0): [(1, ("mask/d0", 1))], ("hashed spans", 0): [(2,)]}
    for (key, at), terms in costs(families, c["layers"], c["positions"] * c.get("chunks", 1), cut=frozenset(c.get("cut", ()))).items():
        if key in PLACES:
            found[PLACES[key], at] = terms
        elif key in "GT":
            found[f"far{len(pieces)} {'tokens' if key == 'G' else 'spans'}", GROUP * at + 5] = terms
        elif key == "H":
            found |= {(f"far{i} tokens", GROUP * at + 5): [(16 * n * k, *x) for k, *x in terms] for i, n in enumerate(pieces)}
    return found


def tiles(c):
    """By tree and bits of a tile."""
    n, own = c["ends"]["lines"] >> 15, costs(tuple(c.get("families", c["usual"])), c["layers"], 0, step=c["grain"], cut=frozenset(c.get("cut", ()))).items()
    ends = {("embedding", 12): [(2 * n, ("mask/d0", 1))], ("head", 12): [(n, ("mask/d0", 1), ("mask/head_byte", 1))]}
    return ends | {(f"tree{at:02}", BITS[key]): terms for (key, at), terms in own if key in BITS}


def product(sizes):
    """Of (size, divisor), each rounded up."""
    factor, masks = 1, set()
    for n, divisor in sizes:
        parts = parts_of(n)
        assert divisor == 1 or len(parts) < 2
        for own, room, _ in parts:
            factor *= 1 if own else -(-room // divisor)
            for mask in own:
                step = divisor
                while mask.unit:
                    mask, step = mask.unit, step * mask.step
                masks.add(("mask/" + mask.name, min(step or 1, mask.room)))
    return factor, masks


def planned_pages(menu):
    tokens, found = menu.settings["slots"] * menu.settings["positions"], defaultdict(list)
    for kind, step, tables in menu.paged:
        for t in (t for t in tables if any(is_roomy(a.size) for a in t.place)):
            factor, masks = product((a.size, 1) for a in t.chunk)
            found[f"{kind} {'tokens' if size(t.along) == tokens else 'spans'}", step].append((factor, *masks | product((a.size, 1) for a in t.along)[1]))
    return found


def planned_tiles(menu):
    found = defaultdict(list)
    for w in (w for w in menu.F.commitments if isinstance(w.long_rows, Tiles)):
        for r, s in ((r, s) for r in w.long_rows.regions if r.bits for s in r.shapes):
            factor, masks = product((a.size, n) for a, n in s.outside(r.bits).items())
            named = {name for name, _ in masks}
            found[w.name, r.bits].append((factor, *masks, *(x for x in product((a.size, int(a.size)) for a in s.w.axes)[1] if x[0] not in named)))
            assert r.places == ROW
    return found


def plain(found, menu):
    """One form for terms that agree on all members: kinds in their parts, and without counts that are 1."""
    owners = [f"mask/start/{m.family}/family" for m in menu.families.values() if menu.serves(m)]

    def parts(switches):
        """The last implies the others."""
        *_, last = sorted(switches, key=lambda x: not x.endswith("/block")) or [""]
        at, _, kind = last.rpartition("/")
        return [f"{at}/{x}" for x in dict(block=("plain", "experts"), state_space=("narrow", "wide")).get(kind, [kind]) if f"{at}/{x}"[5:] not in menu.cut] if last else owners

    same = Counter()
    for place, terms in found.items():
        for k, *masks in terms:
            for x in parts([m for m, _ in masks if m[5:] in menu.switches]):
                same[place, x, frozenset((m, n) for m, n in masks if n < Mask.made[m].room)] += k
    return same


def unlike(menu):
    """Where the plan counts otherwise."""
    for own, due in [(planned_pages, pages)] * bool(menu.paged) + [(planned_tiles, tiles)] * bool(menu.F.plan):
        a, b = plain(own(menu), menu), plain(due(menu.settings), menu)
        yield from sorted({*(a - b).items(), *((x, -n) for x, n in (b - a).items())}, key=repr)


def hold(menu):
    """A batch program of a spec must count as the costs say. A pass for words alone may have another length."""
    c = menu.settings
    if why := "host" in c and ("join" in c) == ("chunks" in c) and not menu.F.program.toy and next(unlike(menu), None):
        sys.exit(f"The plan counts unlike statement/required.py: {why}")
