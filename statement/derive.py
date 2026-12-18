# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Derive: from a spec and parameters to the planner's record, by the texts alone (spec/COMPILER.md)."""

from itertools import product

from statement import fitted, floats, guards, limits, narrow, schemes, spec
from statement.required import weights
from statement.spec import Error, get, kind, options

FAMILIES = dict(int_transformer="ints", int_hybrid="super", int_general="wide")
TILE, SHARE, IDLE = 128, 16, 16  # the last: experts of a frame in bf16 whose text has none


def plain(x):
    return [*map(plain, x[1])] if kind(x) == "list" else None if x == "none" else x


def folds(s):
    """Whether the programs have the model's numbers."""
    return dict(s.families[0].fields[2]).get("range_check") == "keygen"


def is_framed(s):
    """Whether a class in integers proves it."""
    return get(s.families[0].fields, "numerics") in FAMILIES and not folds(s)


def is_toy(par):
    return spec.setting(par, "toy") == "true"


def named_keys(par):
    return {"" if (name := get(x, "name")) == "none" else name[1]: x for x in get(par, "keys")[1]}


def rows(key):
    return (get(key, "length") + 1) // 32 * 32


# Classes in integers


class Walk:
    """What a family's text admits: the ranges of its sizes, and the forms of its layers."""

    def __init__(self, s, family):
        self.s, self.family, self.sizes = s, family, {}
        read = getattr(self, FAMILIES[get(family.fields, "numerics")])
        self.put(width=self.ranges(get(family.fields, "d_model")))
        for x in options(get(family.fields, "layers")):
            self.put(depth=self.ranges(("var", x[1]) if x[0] == "times" else len(x[1])))
        self.places = [
            [form for layer in place for blocks in product(*layer) for form in read(**{x[1]: x for x in blocks})]
            for self.at, place in enumerate(spec.places(family))
        ]

    def put(self, **sizes):
        for key, x in sizes.items():
            self.sizes[key] = sorted({*map(tuple, self.sizes.get(key, []) + x)})

    def each(self, x):
        """The alternatives of a value in this layer."""
        x = self.family.once.get(x[1], x) if kind(x) == "var" else spec.at(x, self.at, self.s) if kind(x) == "by_layer" else x
        return [z for y in x[1] for z in self.each(y)] if kind(x) == "or" else [x]

    def ranges(self, x, unit=1):
        return [[unit * low, unit * high, unit * (step or low)] for low, high, step in (spec.span(self.family, y) for y in self.each(x))]

    def sized(self, block, **keys):
        self.put(**{key: self.ranges(get(block, field)) for key, field in keys.items()})

    def share(self, block, whole, part, key, step):
        """The first size over the second. Beside private sizes the scheme bounds it."""
        a, b = get(block, whole), get(block, part)
        self.put(**{"all_" + key: self.ranges(a)})
        if a == b or type(a) is type(b) is int:
            return self.put(**{key: [[1 if a == b else a // b * (not a % b)] * 3]})
        (low, high), (least, most) = ([pick(y[i] for y in self.ranges(x)) for i, pick in enumerate((min, max))] for x in (a, b))
        self.put(**{key: [[-(-low // (most * step)) * step, min(high // least // step * step, SHARE), step]]})

    def ints(self, Attention, MLP=None, MoE=None):
        self.sized(Attention, key_heads="kv_heads"), self.share(Attention, "heads", "kv_heads", "queries", 1)
        self.put(dense=(dense := self.ranges(get(MLP or get(MoE, "shared"), "hidden"))))
        if MoE:
            self.sized(MoE, experts="experts"), self.sized(get(MoE, "expert"), neurons="hidden")
        reach = {"far" if x == "causal" else "near" for x in self.each(get(Attention, "mask"))}
        return [(["block", "experts" if MoE else "plain", *reach], dense)]

    def super(self, Mamba2=None, Attention=None, MoE=None):
        first, second = [["through"]], [["attention"]]
        if Mamba2:
            self.sized(Mamba2, groups="groups"), self.share(Mamba2, "heads", "groups", "members", 2)
            first = [["state_space", dict(high="wide", low="narrow")[x]] for x in self.each(get(Mamba2, "precision"))]
        if Attention:
            self.sized(Attention, key_heads="kv_heads"), self.share(Attention, "heads", "kv_heads", "queries", 4)
        else:
            self.sized(MoE, experts="experts", picks="top_k", latent="latent")
            self.sized(get(MoE, "expert"), neurons="hidden"), self.sized(get(MoE, "shared"), shared="hidden")
            second = [["experts", "two_bytes" if self.each(get(x, "bytes")) == [2] else "three_bytes"] for x in self.each(get(get(MoE, "expert"), "up"))]
        return [(["layer", *x, *y], []) for x in first for y in second]

    def wide(self, Attention, TiledMLP):
        self.sized(Attention, heads="heads"), self.sized(TiledMLP, ranked="experts", chosen="top_k")
        self.put(dense=(dense := self.ranges(get(TiledMLP, "dense_tiles"), TILE)), neurons=self.ranges(get(TiledMLP, "expert_tiles"), TILE))
        for x in self.each(get(Attention, "mask")):
            x == "causal" or self.sized(x, window="length")
        norms = dict(q=(Attention, "q_norm"), k=(Attention, "k_norm"), o=(Attention, "out_norm"), down=(TiledMLP, "out_norm"))
        norms = [key for key, x in norms.items() if any(y[1] != "Scale" for y in self.each(get(*x)))]
        kinds = {"experts" if n else "plain" for x in self.ranges(get(TiledMLP, "top_k")) for n in x[:2]}
        return [(["block", *kinds, *norms], dense)]


def required(s):
    """The budgets that the text writes. They size the class, and so hold for all families."""
    told = lambda lines: [(x[1], {key: plain(y) for key, y in x[2]}) for x in lines if x[1] != "causal_layer"]
    if s.union and (own := [name for x in s.families for name, _ in told(x.requires)]):
        raise Error(f"require {own[0]} isn't offered in one family of a union; offered: behind the union")
    lines = told(s.requires if s.union else s.families[0].requires)
    found = {name: x.get("max", x) for name, x in lines if name != "activations"}
    return lines and found | {"activations": [served(**x) for name, x in lines if name == "activations"]}


def served(head_weight, causal_weight, **limits):
    """The line, under the length of the keys that it sizes."""
    if weights(n := 64 * (head_weight - 1) * max(causal_weight, 1)) != (head_weight, causal_weight):
        raise Error(f"activations.head_weight = {head_weight} isn't offered beside causal_weight = {causal_weight}; offered: up to 129 beside 0, and 129 beside 2 or more")
    return {"length": n} | limits


def grouped(s, c):
    """Past a chunk layers go in groups."""
    n = c["group"]
    for x in s.families:
        yield not (deep := len(spec.places(x))) % n, f"layers: a greatest depth of {deep} isn't offered past a chunk; offered: multiples of {n}"
        lines = [y for y in (*s.requires, *x.requires) if y[1].startswith("causal_")]
        yield all(get(y, "group") == n for y in lines), f"require: group = {n} is offered"
        yield any("causal" in options(dict(y[2]).get("mask", "causal")) for y in spec.nodes(x.fields, "Attention")), "layers: past a chunk each family offers Attention with mask = causal"
        sees = [all(get(y, "mask") == "causal" for layer in place for y in layer[0]) for place in spec.places(x) if get(x.fields, "numerics") == "int_transformer"]
        written = all(y[0] == "list" for y in options(get(x.fields, "layers")))
        kept = all(written and any(sees[i : i + n]) for i in range(0, len(sees) - n + 1, n))
        yield kept or "causal_layer" in [y[1] for y in lines], f"require causal_layer(group = {n}) is due, or written layers with one of mask = causal in each group"


def narrowing(s):
    """What the commit program holds members to."""
    named = {y for m in s.families for x in (m.fields, *m.once.values()) for y in spec.parts(x) if kind(y) == "file"}
    return {"pattern": spec.full(s), "files": {x[1]: spec.at(x, None, s) for x in sorted(named)}}


def walked(s):
    """Sizes and places by family, and the least depth."""
    written, places = {}, {}
    for x in s.families:
        walk, name = Walk(s, x), FAMILIES[get(x.fields, "numerics")]
        known, more = written.setdefault(name, {}), places.setdefault(name, [])
        known |= {key: sorted({*y, *known.get(key, ())}) for key, y in walk.sizes.items()}
        more += [[] for _ in walk.places[len(more) :]]
        [y.extend(z) for y, z in zip(more, walk.places)]
    return written, places, min(x["depth"][0][0] for x in written.values())


def frame(s):
    """The class. It follows from the model's block, but for the start token."""
    from functions.menu import host, takes
    from functions.menu.crowd import least_line

    if not is_framed(s):
        raise Error("no class in integers proves this model")
    schemes.check(s), limits.on_text(s._replace(blocks=()))
    written, places, least = walked(s)
    c = host.cut(host.shaped(*(get(s.families[0].fields, key) for key in ("context", "vocab")), spec.start(s), written), places, least)
    limits.meet(takes.written(c | {"require": (told := required(s))} | narrowing(s)), grouped(s, c) if "join" in c else ())
    c = (host.required(c, told) if told else host.sized(c, places)) | narrowing(s)
    if why := host.cramped(c) or host.unheld(c, places):
        raise Error(why[0])
    narrow.compiled(c)
    if not least_line(c):
        raise Error("no member was found whose sizes the circuit serves")
    return c


# Records


def model(s, toy=False, host=None):
    """The model's part of the record, and the rows of a chunk, past which a request takes several cards."""
    context, start = get(own := s.families[0].fields, "context"), spec.start(s)
    if folds(s):
        settings = fitted.settings(s, toy)
        turns = {} if "chunk" in settings or toy and context > 1024 else {"turns": -(-context // 32) * 32}
        return {"function": "ints", "settings": settings} | turns, settings.get("chunk")
    if is_framed(s):
        from functions.menu import classes
        from functions.menu.host import cut

        c = cut(classes.listed(host), *walked(s)[1:]) | narrowing(s) if host else frame(s)
        return {"function": "menu", "frame": c | {"ends": c["ends"] | {"start": None if start == "any" else start}}}, "join" in c and classes.longest(c)
    function, shape, fixes = floats.of(s.families[0], toy)
    turns, ends = shape.pop("turns"), {"lines": get(own, "vocab"), "start": None if start == "any" else start}
    found = {"function": function, "shape": shape | {"experts": shape["experts"] or IDLE, "ends": ends}} | ({"fixes": fixes} if fixes else {})
    if get(own, "softmax") == "rounded_scores":
        return found | {"thin": True}, None
    return found | {"turns": turns} | ({"function": "exact", "long": True} if function == "far" else {}), None


def chosen(x):
    return {key: plain(y) for key, y in x[2] if key in ("circuit", "byte_price", "matrices") and y not in ("search", "usual")}


def derive(s, par, host=None):
    """A toy class names its host."""
    toy, keys, cards = is_toy(par), named_keys(par), spec.setting(par, "cards")
    if bool(host) != (toy and is_framed(s)):
        raise Error("a toy class names its host, and nothing else does")
    schemes.check(s, toy)
    limits.on_text(s, par)
    if get(par, "judge_key") != "none":
        from statement.joined import judged

        [derive(*x) for x in judged(s, par)]
    found, chunk = model(s, toy, host)
    picks = {name or "proof": chosen(x) for name, x in keys.items()} | {"ranges": chosen(get(par, "commitment"))}
    found |= {"safeguard": guards.settings(s), "work": get(par, "work"), "chosen": picks}
    found |= {} if "judge" in found["safeguard"] else {"listed": spec.listed(s.blocks)}
    far = {found["function"] == "far" or bool(chunk) and rows(x) > chunk for x in keys.values()}
    if any(far) and get(par, "batching") == "shared":
        raise Error("batching = shared isn't offered past a chunk; offered: whole")
    if host and (required(s) or "require" in found["frame"]):
        raise Error("require: a toy class has no lines but causal_layer, nor has its host")
    if host:  # Its steps follow the cards, and must hold all members.
        found["frame"]["cards"] = cards
        narrow.compiled(found["frame"])
    if found["function"] == "far":
        found["rooms"] = [[name, get(x, "length")] for name, x in keys.items()]
        return found | {"for_tests": True} if toy else limits.check(found) or found
    if len(far) > 1:
        raise Error(f"Key.length: keys up to {chunk} tokens aren't offered beside longer ones; offered: two sets of parameters")
    sizes = [[name, get(x, "slots") // cards, rows(x)] for name, x in keys.items()]
    found["packed"] = get(par, "batching") == "shared"
    if found["function"] == "menu":
        from functions.menu.host import priced

        if any(far):  # The record counts a card's chunks.
            sizes = [[name, get(x, "slots") * rows(x) // (cards * chunk), rows(x)] for name, x in keys.items()]
        found |= {"cards": cards, "dealt": any(far), "packed": found["packed"] or any(far)}
        if ("" in keys) == ("lengths" in found["frame"]):
            raise Error("Key.name: in a class keys have names just past a context of 1024")
        if odd := [n for *_, n in sizes if str(n) not in found["frame"].get("lengths", [str(found["frame"]["positions"])])]:
            raise Error(f"Key.length = {odd[0]} isn't offered; offered: one that the context has, and a line of activations sizes")
        for name, slots, n in () if toy else sizes:
            picks[name or "proof"].setdefault("byte_price", priced(found["frame"], n, slots))
    elif found["function"] == "ints":
        if any(far):
            sizes = [[name, get(x, "slots"), rows(x) // cards] for name, x in keys.items()]
        found |= {"cards": cards, "spread": any(far)}
    found |= dict(zip(("slots", "positions"), sizes[0][1:])) if "" in keys else {"rooms": sizes}
    if found["function"] == "menu" and "" in keys:  # The class has its length.
        del found["positions"]
    return found if toy else limits.check(found) or found


def recorded(s, par, folder, host=None):
    """As record.read_model. The folder has the files that the texts name."""
    import record

    return record.checked(derive(s, par, host), folder / "none") | {"specs": spec.texts(s) | {"par": spec.canonical(par)}}
