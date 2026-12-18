# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether a member's sizes keep the lines that a class requires (spec/semantics/class.md)."""

from collections import Counter

from statement.values import get, kind

PARTS, GROUPS = 4, 64
up = lambda a, b: -(-a // b)


def sizes(layer):
    """What costs read of a layer whose values are all given."""
    own, found = {x[1]: x for x in layer}, Counter()
    on = lambda x, key: int(kind(y := dict(x[2]).get(key)) == "node" and y[1] != "Scale")
    if x := own.get("Attention"):
        found.update(heads=get(x, "heads"), kv=get(x, "kv_heads"), causal=int(get(x, "mask") == "causal"), qk=on(x, "q_norm") + on(x, "k_norm"), o=on(x, "out_norm"))
    if x := own.get("Mamba2"):
        found.update(scan=get(x, "heads"), groups=get(x, "groups"), wide=int(get(x, "precision") == "high"))
    if x := own.get("MLP"):
        found.update(dense=get(x, "hidden"))
    if x := own.get("MoE"):
        expert = dict(get(x, "expert")[2])
        found.update(experts=get(x, "experts"), top=get(x, "top_k"), dense=get(get(x, "shared"), "hidden"), hidden=expert["hidden"])
        found.update(bytes=get(expert["up"], "bytes") if "up" in expert else 0)
    if x := own.get("TiledMLP"):
        found.update(dense=128 * get(x, "dense_tiles"), down=on(x, "out_norm"), top=get(x, "top_k"))
        found.update(dict(experts=get(x, "experts"), hidden=128 * get(x, "expert_tiles")) if found["top"] else {})
    return found


def steps(hidden):
    return hidden // (384 if hidden % 256 else 256)


def activations(scheme, w, x, c, a, j):
    """Of a layer at place j of its group: measure, lag, cost, and whether it keeps its stage under blockwise."""
    h, far, t = x["heads"] // 4, c > 1, x["top"]
    if scheme == "int_hybrid":
        if m := x["scan"] // 2:
            yield from (("A", 1, 4 * w), ("A", 2, 2 * m), ("A", 3, m + 4 * x["groups"]), ("C", 1, w), ("R", 1, 3 * m + 4 * x["groups"] + 2))
        if h:
            yield from (("A", 1, 4 * w), ("A", 2, (16 if far else 4) * h), ("A", 3, a * h, j == 3), ("A", max(6 - j, 4) if far else 4, 4 * h + 4 * x["kv"]))
            yield "R", 1, (2 * c + 3 if far else 4) * h + 2
        else:
            yield from (("A", 1, 4 * w + 8), ("A", 2, x["dense"] // 256 + 8), ("A", 3, steps(x["hidden"]) * t), ("C", 1, 2), ("R", 1, 3 * t + 6))
        return
    yield from (("A", 1, 4 * w + (8 if far else 4) * h), ("A", 2, a * h, True), ("A", 2, x["dense"] // 128 + t * x["hidden"] // 128), ("A", 3, 4 * w * (1 + bool(t))), ("C", 1, h))
    if scheme == "int_general":
        yield from (("A", 3, 6 * h), ("R", 1, 4 * h + 4 + 6 * h * x["qk"] + 2 * (x["o"] + x["down"]) + 42 * bool(t)))
    else:
        yield ("A", 6 - j, 4 * h + x["kv"], True) if far else ("A", 3, 2 * h + x["kv"])
        yield "R", 1, (12 + (4 * c - 4) * x["causal"] if far else 4) * h + 4 + (x["experts"] // 4 + 1) * bool(t)


def costs(scheme, width, layers, depth, a, c):
    """By measure and stage, or for G by group, at these weights."""
    w = width // 512
    found = Counter({("A", 1): 4 * w} | {("C", i + 1): w for i in range(depth)})
    for i, x in enumerate(layers):
        g, j = divmod(i, 4)
        for measure, lag, cost, *stays in activations(scheme, w, x, c, a, j):
            moves = c > 1 and measure == "A" and not any(stays)
            if moves and (lag, j) in ((2, 0), (3, 3)) and i:
                found["G", g - (j == 0)] += cost
            else:
                found[measure, i + lag - (moves and lag == 3 and j == 0 < i)] += cost
        found["G", g] += 128 * (x["heads"] // 4) * x["causal"] * (c > 1)
    return found


def tiles(scheme, w, x):
    """Of a layer: measure, lag and cost, but for the dense neurons of parted."""
    h, e, r = x["heads"] // 4, x["experts"] // 8, x["hidden"] // 128
    if scheme == "int_transformer":
        yield from ((2, 3, up(w, 4) * (4 * h + 6 * x["kv"] // 4)), (0, 2, w * (e // 4) * (up(r, 8) + 2 * up(r, 4))), (2, 2, up(e, 16)))
    elif scheme == "int_general":
        yield from ((2, 2, w * up(h, 4) * x["o"]), (2, 3, 9 * up(w, 4) * h + w * up(h, 4)), (2, 1, up(e, 16)), (0, 2, e * (up(w, 8) * up(r, 4) + 2 * w * up(r, 16))))
    else:
        if q := x["groups"]:
            o = x["scan"] // (2 * q)
            yield from ((1, 1, up(w, 2) * up(o, 4) * (1 + x["wide"])), (2, 2, 3 * q * o + 3 * q), (2, 3, 3 * q * o + 3 * q * up(w, 8)))
        if h:
            yield from ((2, 1, w * up(x["kv"], 4) * h // x["kv"]), (2, 4, 2 * x["kv"] + 3 * up(w, 4) * h))
        else:
            v = steps(x["hidden"])
            yield from ((1, 1, w), (2, 1, up(w, 4) + 2 * up(w, 2)), (1, 2, 3 * w))
            if x["hidden"] % 256:
                yield from ((2, 2, up(v, 4)), (0, 2, 5 * up(e, 16) * v), (0, 3, 3 * x["bytes"] * up(e, 16) * v))
            else:
                yield from ((2, 2, up(v, 8)), (0, 2, 5 * up(e, 16) * up(v, 2)), (0, 3, x["bytes"] * up(e, 8) * v))


def parted(hidden):
    """The ways to lay these neurons in equal parts."""
    return [(p, hidden // 128 // p) for p in range(1, PARTS + 1) if hidden % (128 * p) == 0 and hidden <= 128 * p * GROUPS]


def weights(scheme, width, layers, depth, pair, last):
    w, found, at = width // 512, Counter(), lambda stage: max(stage // 2, 1)
    most = lambda p: last if p == (depth + 3) // 2 else pair
    for i, x in enumerate(layers):
        for measure, lag, cost in tiles(scheme, w, x):
            found[measure, at(i + lag)] += cost
    yield from (f"{n} tiles of {('experts', 'dense', 'other')[m]} weights in pair {p}" for (m, p), n in sorted(found.items()) if n > most(p)[m])
    ways = {(found[1, 1],)}  # the dense tiles of the pairs so far, for each way that is left
    for i, x in enumerate(layers if scheme != "int_hybrid" else ()):
        new = set()
        for way, (p, g) in ((way, y) for way in ways for y in parted(x["dense"])):
            own = [*way, *[found[1, at(i + 2)]] * (at(i + 2) > len(way))]
            own[at(i + 1) - 1] += p * w * x["down"]
            own[-1] += p * w * (1 + 2 * up(g, 32))
            if all(n <= most(k)[1] for k, n in enumerate(own, 1)):
                new.add((*[0] * (len(own) - 1), own[-1]))
        if not (ways := new):
            yield f"the dense weights of layer {i} pass their pair's tiles"
            return


def passed(scheme, width, layers, depth, lines):
    """What these sizes don't keep."""
    for _, name, fields in lines:
        own = {key: [*x[1]] if kind(x) == "list" else x for key, x in fields}
        runs = [layers[i : i + n] for n in [own.get("group", 1)] for i in range(0, len(layers), n)]
        if name == "activations":
            for (measure, s), n in sorted(costs(scheme, width, layers, depth, own["head_weight"], own["causal_weight"]).items()):
                key = dict(A="max", C="checkpoints", R="row_scalars", G="merge")[measure]
                late = measure == "A" and s > depth and n > own["tail"][min(s - depth - 1, 2)]
                if late or own[key] != "none" and n > own[key]:
                    yield f"activations(head_weight = {own['head_weight']}, causal_weight = {own['causal_weight']}): {n} at stage {s} pass {'tail' if late else key}"
        elif name == "weights":
            yield from (f"weights: {why}" for why in weights(scheme, width, layers, depth, **own))
        elif name == "causal_heads":
            yield from (f"causal_heads: {n} in a group of layers" for run in runs if (n := sum(x["heads"] * x["causal"] for x in run)) > own["max"])
        elif any(len(run) == own["group"] and not any(x["causal"] for x in run) for run in runs):
            yield "causal_layer: a whole group of layers has none with mask = causal"


def misfit(member, depth, lines):
    """Why a member breaks a line, or nothing. 'depth' is the class's greatest."""
    layers = [sizes(x[1]) for x in get(member, "layers")[1]] if lines else ()
    return next(passed(get(member, "numerics"), get(member, "d_model"), layers, depth, lines), None)
