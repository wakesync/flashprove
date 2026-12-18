# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The costs of blocks, and a class's require lines as lines of its commit program (spec/semantics/class.md, "Require lines").

A term is a factor and pairs (mask, n), each the mask's live entries over n, rounded up. A line (most, B, terms) says that they add up to at most B.
"""

from collections import defaultdict
from functools import cache
from math import prod

CHUNK, GROUP = 8192, 4
SHORT = dict(
    ints=dict(w="d0", h="head0 query", p="L/dense", g="L/dense_groups", r="routed0_groups"),
    super=dict(w="d0", h="key_head query0", m="group member0"),
    wide=dict(w="d0", h="wide_head0", p="L/wide/dense", g="L/wide/dense_groups", r="wide_group", e="wide_expert"),
)
# By switch: measure and lag, factor, masks. x|y is x within a chunk and y past it. Words stand for numbers of costs(). S is layout alone.
COSTS = {
    "ints/block": "A1 4 w; A1 4|8 h; scores2 a h; A2 1 p g; keys3 2|4 h; keys3 4 head0; A3 4 w; C1 1 h; R1 4|12 h; R1 4;"
    " Y2 1 p w; Y2 2 p w g:32; Z3 4 w:4 h; Z3 6 w:4 head0",
    "ints/far": "R1 far h; G0 128 h; H0 4 h",
    "ints/experts": "A2 1 r; A3 4 w; R1 8 expert0; R1 1; X2 1 w expert0 r:8; X2 2 w expert0 r:4; Z2 1 expert0:4",
    "super/state_space": "A1 4 w; A2 2 m; A3 1 m; A3 4 group; C1 1 w; R1 3 m; R1 4 group; R1 2; S1 3 m; S2 2 m; S3 5 m;"
    " Z2 3 m; Z2 3 group; Z3 3 m; Z3 3 group w:8",
    "super/narrow": "Y1 1 w:2 member0:4",
    "super/wide": "Y1 2 w:2 member0:4",
    "super/attention": "A1 4 w; A2 4|16 h; scores3 a h; keys4 4 h; keys4 4 key_head; R1 4|whole h; R1 2; G0 0|128 h; H0 0|4 h;"
    " Z1 1 w key_head:4 query0; Z4 2 key_head; Z4 3 w:4 h",
    "super/experts": "A1 4 w; A1 8; A2 1 s0_groups; A2 8; A3 1 m0 pick; C1 2; R1 3 pick; R1 6; S1 8 expert;"
    " Y1 1 w; Z1 1 w:4; Z1 2 w:2; Y2 3 w; Z2 1 m0:8; X2 5 expert:16 m0:2; X3 1 L/bytes expert:8 m0",
    "wide/block": "A1 4 w; A1 4 h; scores2 a h; A2 1 p g; A3 6 h; A3 4 w; C1 1 h; R1 4 h; R1 4; Y2 1 p w; Y2 2 p w g:32; Z3 9 w:4 h; Z3 1 w h:4",
    "wide/q": "R1 6 h",
    "wide/k": "R1 6 h",
    "wide/o": "R1 2; Z2 1 w h:4",
    "wide/down": "R1 2; Y1 1 p w",
    "wide/experts": "A2 1 L/wide/chosen r; A3 4 w; R1 42; S1 8 e; Z1 1 e:16; X2 1 e w:8 r:4; X2 2 e w r:16",
}


WIDER = "Z2 1 m0:4; X2 5 expert:16 m0; X3 3 L/bytes expert:16 m0"  # the last three of super's experts at the step 384


def weights(n):
    """head_weight and causal_weight of the line that sizes keys of n rows."""
    return min(n, CHUNK) // 64 + 1, n // CHUNK * (n > CHUNK)


def placed(kind, lag, i, far):
    """The measure, and the stage, group or pair."""
    j, measure = i % GROUP, dict(scores="A", keys="A").get(kind, kind)
    if kind in "XYZGH":
        return kind, max((i + lag) // 2, 1) if lag else i // GROUP
    if far and kind == "keys":
        return measure, i + max(GROUP + 2 - j, lag)
    if far and kind in "AS" and (lag, j) in ((2, 0), (3, GROUP - 1)) and i:
        return dict(A="G", S="T")[kind], (i - 1) // GROUP
    return measure, i + lag - (far and lag == 3 and not j and i > 0)


@cache
def costs(families, layers, n, chunk=CHUNK, step=256, cut=()):
    """The terms by measure and place, for requests of n tokens."""
    far, found = n > chunk, defaultdict(list, {("A", 1): [(4, ("mask/d0", 1))]})
    numbers = dict(a=min(n, chunk) // 64 + 1, far=4 * n // chunk - 4, whole=2 * n // chunk + 3)
    for i in range(layers):
        found["C", i + 1].append((1, ("mask/d0", 1)))
        for switch, rows in (x for x in COSTS.items() if x[0].split("/")[0] in families and (far or x[0] != "ints/far") and f"layer{i}/{x[0]}" not in cut):
            rows = rows.split(";")
            rows[-3:] = WIDER.split(";") if (switch, step) == ("super/experts", 384) else rows[-3:]
            for at, factor, *masks in map(str.split, rows):
                masks = [(y, int(k or 1)) for x, _, k in (x.partition(":") for x in masks) for y in SHORT[switch.split("/")[0]].get(x, x).split()]
                if factor := numbers.get(x := factor.split("|")[-far]) or int(x):
                    own = (("mask/" + x.replace("L/", f"layer{i}/"), k) for x, k in [("L/" + switch, 1), *masks])
                    found[placed(at[:-1], int(at[-1]), i, far)].append((factor, *own))
    return dict(sorted(found.items()))


def bounds(c):
    """What is bounded, the bound and the terms."""
    due, layers, rooms = c.get("require", {}), c["layers"], c.get("lengths", {0: c}).values()
    families = tuple(x for x in c.get("families", c["usual"]) if not all(x in room.get("without", ()) for room in rooms))
    chunk = max(room["positions"] for room in rooms) if "join" in c else CHUNK
    of = lambda n, keys: (x for key in keys for x in costs(families, layers, n, chunk, c.get("grain"), frozenset(c.get("cut", ()))).items() if x[0][0] == key)
    for x in due.get("activations", ()):
        for (key, at), terms in of(x["length"], "ACRG"):
            name = dict(A="max", C="checkpoints", R="row_scalars", G="merge")[key]
            if key == "A" and at > layers and x["tail"][late := min(at - layers, 3) - 1] < x["max"]:
                yield f"activations.tail at the weights {weights(x['length'])}", x["tail"][late], terms
            else:
                yield f"activations.{name} at the weights {weights(x['length'])}, {'group' if key == 'G' else 'stage'} {at}", x[name], terms
    for (key, at), terms in of(chunk, "XYZ") if "weights" in due else ():
        name = "last" if at == (layers + 3) // 2 else "pair"
        yield f"weights.{name}[{'XYZ'.index(key)}] in pair {at}", due["weights"][name]["XYZ".index(key)], terms
    for (_, at), terms in of(2 * chunk, "H") if "causal_heads" in due else ():
        yield f"causal_heads in group {at}", due["causal_heads"], terms


def lines(c):
    """Those of the frame with all kinds, without the terms of kinds that are cut."""
    found, cut = dict.fromkeys((most, tuple(terms)) for _, most, terms in bounds(c | {"cut": ()})), {*c.get("cut", ())}
    return [("most", most, own) for most, terms in found if (own := tuple(x for x in terms if x[1][0][5:] not in cut))]


def word(c):
    """In Lean's line-up."""
    due = c.get("require", {})
    found = [[0, *weights(x["length"]), x["max"], *x["tail"], x["checkpoints"], x["row_scalars"], x["merge"] if "join" in c else 0] for x in due.get("activations", ())]
    found += [[1, *x["pair"], *x["last"]] for x in [due.get("weights")] if x] + [[2, due[x]] for x in due.keys() & {"causal_heads"}]
    return " ".join(map(str, [" budgets", len(found), *(n for x in found for n in (len(x), *x))])) * bool(found)


def total(terms, live):
    return sum(k * prod(-(-live(m) // n) for m, n in masks) for k, *masks in terms)


def passed(c, live):
    """The lines that these live entries break."""
    return (f"{what}: {n}, where at most {most} is due" for what, most, terms in bounds(c) if (n := total(terms, live)) > most)
