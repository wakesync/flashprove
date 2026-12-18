# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A small member of a class that a spec narrows, without fitted numbers (spec/COMPILER.md). It is a fixed function of the class."""

import re
from itertools import product
from math import prod as product_of

from functions.ints.settings import GROUP, HEAD
from functions.ints.wide import FINER, NORMED, usual
from functions.menu import classes, required
from functions.menu.broad import ANGLES
from functions.menu.hybrid import Hybrid
from functions.menu.narrowed import parted
from functions.menu.rules import Menu
from plan.rooms import Mask
from statement import narrow

STEPS, AHEAD, LAST = 10**6, 60, "model/wide/last"


def forms(family, c):
    """The bits of a live layer, the plainest first."""
    if family == "super":
        for form in map("".join, product(("", "N", "M"), "*EF")):
            yield {f"mask/{key}": int(bool(on)) for key, on in Hybrid.switches(form).items()} | {"form": form}
        return
    kinds = ({"mask/block": 1, "mask/plain": 1 - x, "mask/experts": x} for x in range(2))
    if family == "wide":
        for kind, table, *on in product(kinds, range(-1, ANGLES), *[range(2)] * len(NORMED)):
            turns = {"still": int(table < 0)} | {f"pick@{j}": int(j == table) for j in range(ANGLES)}
            yield kind | turns | {f"mask/{x}": y for x, y in zip(NORMED, on)}
        return
    ways = [{"turns": x} for x in range(2)]
    if "join" in c:
        ways = [{"turns": 0, "mask/far": 1, "mask/near": 0}, *(x | {"mask/far": 0, "mask/near": 1} for x in ways)]
    yield from (kind | x for kind, x in product(kinds, ways))


def rooms(c):
    Mask.made.clear()
    Menu(c := classes.uncut(c) | {"layers": 1}, next(classes.samples(c)), trial=True, plan=False, steps=False)
    return {name: mask.room for name, mask in Mask.made.items()}


def solved(c, family, depth, room, given={}, patient=set()):
    """Settings of all names that the lines read, beside the given ones. A patient family has more steps, until they run out once."""
    limits = {x[1]: x[2:] for x in narrow.lines(c) if x[0] == "word"}

    def options(name, known):
        layer, own, rest = re.fullmatch(r"(?:mask/)?(?:layer(\d+)/)?(?:(ints|super|wide)/)?(.*)", name).groups()
        if name.startswith("mask/start/"):
            return [{name: int(family in name.split("/"))}]
        if name == narrow.HEATS:
            return [{name: x} for x in range(1 + (family == "ints"))]
        if name == LAST:
            return [{name: x} for x in range(c["rooms"]["width"] // c["channels"])]
        if name == "mask/group" and "join" in c:
            return [{name: c["cards"]}]
        if layer and (int(layer) >= depth or own not in (None, family)):
            return [{name: 0}]
        if own and rest in ("block", "layer"):
            return [{name: 1}]
        if own and re.sub(r"layer\d+/\w+/", "", name) in next(forms(own, c)):
            named = lambda key: re.sub("^(mask/)?", rf"\1layer{layer}/{own}/", key)
            found = ({named(key): x for key, x in form.items()} for form in forms(own, c))
            found = [x for x in found if all(given.get(key, n) == n for key, n in x.items() if key != named("form"))]
            return apart(found, own, int(layer), known) if "join" in c else found
        return [{name: n} for n in range(1, room[re.sub(r"layer\d+", "layer0", name)] + 1)]

    def apart(found, own, i, known):
        """Far layers of a group share their pages."""
        far = lambda j: f"mask/layer{j}/{own}/" + dict(ints="far", super="attention")[own]
        others = sum(known.get(far(j), 0) for j in range(i - i % c["group"], i - i % c["group"] + c["group"]) if j != i)
        heads = 4 * product_of(known.get(f"mask/{x}", 1) for x in dict(ints=("query", "head0"), super=("query0", "key_head"))[own])
        found = [x for x in found if not (others and x[far(i)]) or (others + 1) * heads <= classes.FAR_HEADS]
        return sorted(found, key=lambda x: others and x[far(i)])

    def run(name):
        """What gives its value."""
        return re.sub(r"\+|@\d+", "", name) if name.startswith(("mask/", LAST)) else name

    def value(name, known):
        n, at = known.get(run(name), 0), name.partition("@")[2]
        return n if name.rstrip("+") == run(name) else int(n == int(at) if name.startswith(LAST) else n > int(at))

    def dead(lines, known, ahead):
        """Whether one of the next lines refuses a layer's bits, whatever the sizes."""
        while lines and (ahead := ahead - 1) > 0:
            x, lines = lines
            if x[0] in ("word", "lever") or not all(run(y := bit.lstrip("!")) in known and value(y, known) != (bit[0] == "!") for bit in x[1]):
                continue
            match x:
                case "off", _:
                    return True
                case "same", _, (_, *masks), due if 0 in map(known.get, masks) and not [*narrow.factored(0, due, known, limits)]:
                    return True
                case "choice", _, picks if all(dead(chained(own, None), known | {pick: 1}, ahead) for pick, own in picks):
                    return True

    def step(x, rest, known):
        """What may follow: pairs of the lines that are left and what is known."""
        missing = lambda names: [((x, rest), z) for y in names[:1] for more in options(y, known) if not dead((x, rest), z := known | more, AHEAD * (len(more) > 1))]
        if x[0] == "word":
            return [(rest, known)]
        for bit in x[3 if x[0] == "lever" else 1]:
            if (name := run(bit.lstrip("!"))) not in known and name not in limits:
                return missing([name])
            if value(bit.lstrip("!"), known) == (bit[0] == "!"):
                return [(rest, known)]
        match x:
            case "choice", _, picks:
                return [(chained(own, rest), known | {pick: 1}) for pick, own in picks]
            case "same", _, (1, far), (lost,) if "/far@" in far:  # The widest window serves.
                return [(rest, known | ({far.partition("@")[0]: int(far.partition("@")[2])} if lost else {}))]
            case ("same", _, (unit, *masks), due) | ("most", _, due, (unit, *masks)):
                if unknown := [run(y) for y in masks if run(y) not in known]:
                    return missing(unknown)
                n = unit * product_of(value(y, known) for y in masks)
                return [(rest, y) for y in (narrow.factored(n, due, known, limits) if x[0] == "same" else [known] * (n <= due))]
            case "lever", name, word, _, numbers:
                fixed = {f"{name}/{word.place}": (word, numbers)} | (name == "pin" and parted(word, numbers)[0] or {})
                return [(rest, known | fixed)] * all(known.get(key, y) == y for key, y in fixed.items())
        return []

    left = [(chained(narrow.compiled(c), None), given)]
    for _ in range(STEPS * (10 if family in patient else 1)):
        if not left:
            return
        lines, known = left.pop()
        if lines:
            left += reversed(step(*lines, known))
        else:
            yield {name: low for name, (low, _) in limits.items()} | known
    patient.discard(family)


def chained(lines, rest):
    for x in reversed(lines):
        rest = x, rest
    return rest


def model_of(c, family, depth, known):
    """None, if the host's own rules refuse these sizes."""
    size = lambda unit, *masks: unit * product_of(known.get(f"mask/{x}", 1) for x in masks)
    bit = lambda i, key: known.get(re.sub("^(mask/)?", rf"\1layer{i}/{family}/", key), next(forms(family, c))[key])
    known = {"mask/group": c["cards"]} | known if "join" in c else known
    cards, width = c["cards"], size(c["channels"], "d0")
    if family == "super":
        config = dict(
            width=width,
            heads=size(2, "group", "member0"),
            groups=size(1, "group"),
            queries=size(4, "query0", "key_head"),
            key_heads=size(1, "key_head"),
            latent=c["rooms"]["latent"],
            experts=size(cards, "expert"),
            chosen=size(1, "pick"),
            neurons=size(c.get("grain", 256), "m0"),
            shared=size(256, "s0", "s0_groups"),
            pattern=(kinds := "".join(bit(i, "form") for i in range(depth))).replace("N", "M").replace("F", "E"),
            downs=kinds,
        )
        fine = config["chosen"] <= config["experts"]
        return {"family": family, "config": config} | classes.NO_ENDS if fine else None
    if family == "wide":
        return tiled(c, depth, known, size, bit)
    layers = []
    shape = dict(
        queries=size(1, "query"),
        key_heads=size(4, "head0"),
        neurons=size(GROUP, "routed0", "routed0_groups"),
        experts=size(4 * cards, "expert0"),
    )
    for i in range(depth):
        own = shape | dict(width=width, dense=size(GROUP, f"layer{i}/dense", f"layer{i}/dense_groups"))
        plain, routed = (made := classes.unfitted(c, own, [0, 1], family, rotary=bool(bit(i, "turns"))))["settings"]["layers"]
        layers.append(routed | {"halves": plain["halves"] + routed["halves"][1:]} if bit(i, "mask/experts") else plain)
    made |= {"settings": made["settings"] | {"layers": layers}}
    if "join" not in c:
        return made
    far, group = [bool(bit(i, "mask/far")) for i in range(depth)], c["group"]
    if not all(any(far[i : i + group]) for i in range(0, depth - group + 1, group)):
        return None
    made["settings"]["layers"] = [layer | {"far": x} for layer, x in zip(layers, far)]
    made["settings"]["warmth"] = classes.WARMTH if known.get(narrow.HEATS) else classes.WARMTH[:1] * len(classes.WARMTH)
    return made


def tiled(c, depth, known, size, bit):
    cards, layers = c["cards"], []
    experts = cards * known.get("mask/wide_expert", -(-c["rooms"]["ranks"] // cards))
    shape = dict(width=size(c["channels"], "d0"), queries=1, key_heads=size(4, "wide_head0"), neurons=size(GROUP, "wide_group"), experts=experts)
    for i in range(depth):
        own = shape | dict(dense=size(GROUP, f"layer{i}/wide/dense", f"layer{i}/wide/dense_groups"))
        norms = {x: {"eps": 0, "target": 1 << FINER} | ({"weights": [1] * shape["key_heads"] * HEAD} if bit(i, "mask/" + x) else {}) for x in "qk"}
        more = usual(own) | {"norms": usual(own)["norms"] | norms, "second": {x: bool(bit(i, "mask/" + x)) for x in ("o", "down")}}
        more |= {"angles": bit(i, "pick@1") - bit(i, "still"), "chosen": size(1, f"layer{i}/wide/chosen")}
        plain, routed = (made := classes.unfitted(c, own, [0, 1], "wide", more=more))["settings"]["layers"]
        layers.append(routed | {"halves": plain["halves"] + routed["halves"][1:]} if bit(i, "mask/experts") else plain)
    if experts < c["rooms"]["ranks"] and any(x["router"] for x in layers):
        return None
    return made | {"settings": made["settings"] | {"angles": [[2, [0] * HEAD]] * 2, "layers": layers}}


def least(c):
    """The member and its words beside the masks, or None."""
    room, patient = rooms(c), {*narrow.viewed(c)}
    for family, depth in product(narrow.viewed(c), range(1, c["layers"] + 1)):
        for known in solved(c, family, depth, room, patient=patient):
            if model := model_of(c, family, depth, known):
                if keeps(c, model):
                    return model, beside(known)
                break


def keeps(c, model):
    """Whether it keeps the require lines."""
    "require" in c and Menu(c, model, trial=True, plan=False, steps=False)
    return not any(required.passed(c))


def beside(known):
    return {x: n for x, n in known.items() if not x.startswith("mask/") and type(n) is not str}


def words_of(c, model):
    """The same for the masks that were made last, which are this model's; or None, if it has no member's sizes."""
    if any(required.passed(c)):
        return None
    masks = {name: mask.live for name, mask in Mask.made.items() if not mask.unit}
    found = next(solved(c, model["family"], len(classes.sizes(c, model)["kinds"]), {}, masks), None)
    return None if found is None else beside(found)
