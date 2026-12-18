# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The language of models (spec/MODELS.md)."""

from collections import namedtuple

from statement.syntax import blocks_of
from statement.values import BLOCKS, LARGEST, LEFT, LONGEST, SCHEMES, Error, Names, changed, choice, distinct, get, kind, lacking, listed, mapped, node, parts, small, typed, weight

# By variable, (least, most, step) of a size, or else its value. The fields that variants set are None until one is picked.
Model = namedtuple("Model", "bounds fields once requires variants", defaults=[{}, (), ()])
Spec = namedtuple("Spec", "families union requires prove blocks files written", defaults=[(), None, (), {}, None])  # constants.py sets the last
SHARED = "vocab", "used_tokens", "context"


def options(x):
    return x[1] if kind(x) == "or" else [x]


def layers(x, names):
    known = {}

    def alternatives(x, read):
        return distinct(choice(map(read, x[1])), "layers") if kind(x) == "or" else read(x)

    def block(x):
        if id(x) not in known:
            known[id(x)] = x, typed(x, BLOCKS, "a place in a layer", names)
        return known[id(x)][1]

    def layer(x):
        if all(kind(y) == "list" and y[1] for y in options(x)):
            return alternatives(x, lambda y: listed(alternatives(z, block) for z in y[1]))
        return listed([alternatives(x, block)])

    def stack(x):
        if kind(x) == "times" and len(x[2]) == 1 and names.bounds.get(x[1], [0])[0]:
            return "times", x[1], layer(x[2][0])
        if kind(x) != "list" or not x[1]:
            raise Error("layers takes a list of layers, or a variable from 1 on * [one layer]")
        return listed(map(layer, x[1]))

    return alternatives(x, stack)


def required(items):
    names = Names("require")
    found = [typed(small(x[1], names), [*names.language.nodes], "require", names) for _, x in items if x[0] == "require"]
    rank = lambda x: ([*names.language.nodes].index(x[1]), *map(dict(x[2]).get, ("head_weight", "causal_weight")))
    return distinct(("list", [*map(rank, found)]), "require") and tuple(sorted(found, key=rank))


def numerics(items):
    match dict(items).get("numerics", ("name", "real")):
        case "name", name if name in ("real", *SCHEMES):
            return name
        case "name", name:
            raise lacking(name, f"numerics = {name} isn't offered; offered: {', '.join(SCHEMES)}, and real in sources")
    raise Error("numerics takes a word")


def model(items, family, notes, sizes):
    names, variants = Names(numerics(items)), {}
    fields = names.language.nodes["model"]
    names.fills = "constants" in fields and dict(items).get("constants", ["none"])[0] == "file"
    for name, x in items:
        if x[0] == "variant":
            variants[name] = name not in variants and [(key, small(y, names)) for key, y in x[1]]
        elif variants:
            raise Error("variants stand last")
        elif x[0] in ("bounds", "once"):
            (names.bounds if x[2:] else names.once)[name] = x[1:] if x[2:] else small(x[1], names)
            names.bind(name, ("var", name))
        elif x[0] != "require":
            names.bind(name, small(x, names))
    if unread := sorted(names.unread - fields.keys()):
        raise lacking(unread[0], f"{unread[0]} is no field of a model, and isn't used", names.language)
    sizes.append(weight(names.get("layers"), {}))
    if sum(sizes) > LARGEST:
        raise Error("the models are too large when they are written out")
    given = [(key, layers(x, names) if key == "layers" else x) for key, x in names.items() if key in fields]
    if (names.bounds or names.once or family) and "used_tokens" not in names:
        given.append(("used_tokens", "private"))
        notes.append("used_tokens is written beside variables and in families")
    keys = [key for key, f in fields.items() if f.varies]
    if variants and (family or len(variants) < 2 or not all(x and sorted(dict(x)) == sorted(keys) for x in variants.values())):
        raise Error(f"a lone model has no variant, or several with their own names, which set {' and '.join(keys) or 'fields that only bf16 has'}")
    whole, *_ = each = [node("model", given + x, names) for x in variants.values() or [[]]]
    varied = distinct(("list", tuple(tuple((key, get(x, key)) for key in keys) for x in each if variants)), "variants")[1]
    whole = changed(whole, **dict.fromkeys(keys * bool(variants)))
    if any(kind(y) == "by_layer" for x in (*(z for _, z in whole[2][:-1]), *names.once.values()) for y in parts(x)):
        raise Error("by_layer stands in the blocks of layers alone, and in no variable")
    once = {name: x for name, (*_, x) in names.values.items()}
    if dict(whole[2]).get("constants", "none") != "none" and not names.fills:
        raise Error("constants takes file(..) itself")
    for name, x in once.items():
        if LEFT in parts(x):
            raise Error(f"{name}: a variable has all its fields")
        if kind(x) in ("upto", "var") or not any(y == "private" or kind(y) in ("or", "upto") for y in parts(x)):
            raise Error(f"{name}: a variable has bounds, or a value with a choice or private in it")

    def uses(*some, closed=()):
        for x in (y for z in some for y in parts(z, closed) if kind(y) in ("var", "times")):
            yield from uses(*[once[x[1]]] * (x[1] in once)) if x[1] in once else ()
            yield x[1]

    stacks = get(whole, "layers")
    read, counts = [*uses(*(x for _, x in whole[2][:-1]), *blocks_of(stacks))], [*uses(stacks, closed=BLOCKS)]
    if twice := [x for x in counts if (read + counts).count(x) > 1]:
        raise Error(f"{twice[0]}: a count of layers has one use")
    new = {name: f"v{i}" for i, name in enumerate(dict.fromkeys(read + counts), 1)}
    if lost := sorted({*names.bounds, *names.once} - new.keys()):
        raise Error(f"{lost[0]} isn't used")
    rename = lambda y, known={}: mapped(lambda x: (x[0], new[x[1]], *x[2:]) if kind(x) in ("var", "times") else known.get(x, x), y, BLOCKS * bool(known))
    blocks = {x: rename(x) for x in blocks_of(stacks)}
    bounds, once = ({new[name]: f(own[name]) for name in new if name in own} for own, f in ((names.bounds, tuple), (once, rename)))
    return Model(bounds, rename(whole, blocks), once, required(items), varied), ({y: x for x, y in new.items()}, [*variants])


def read(name, given, notes):
    """The Spec, and the names of its families with those of their variables and variants."""
    sizes, (*others, (_, union, items)) = [], given
    if len({x[0] for x in given}) < len(given):
        raise Error("two models have one name")
    if sorted(union or []) != sorted(x[0] for x in others) or union and (not union[1:] or any(x[1] for x in others)):
        raise Error("a file has one model, or families and, last, the union that names each once")
    models = {key: model(x, bool(union), notes, sizes) for key, _, x in others or given}
    families = [models[x] for x in union or [name]]
    if apart := [key for key in SHARED if len({get(x.fields, key) for x, _ in families}) > 1]:
        raise Error(f"the families differ in {apart[0]}")
    if len({get(x.fields, "numerics")[:4] for x, _ in families}) > 1:
        raise Error("the families differ in numerics, which only schemes in integers may")
    return Spec([x for x, _ in families], bool(union), required(items) if union else ()), [(y, *x) for y, (_, x) in zip(union or [name], families)]


def picked(s, number):
    """With the fields of this variant, counted from 1."""
    [own] = s.families
    return s._replace(families=[own._replace(fields=changed(own.fields, **dict(own.variants[number - 1])))], prove=number)


def replaced(x, name, **fields):
    """In all constructors of this name."""
    return mapped(lambda y: (*y[:2], tuple((k, fields.get(k, z)) for k, z in y[2])) if kind(y) == "node" and y[1] == name else y, x)


def nodes(x, *names):
    return [y for y in parts(x) if kind(y) == "node" and y[1] in names]


def span(m, x):
    """Least, most and step of a size."""
    if kind(x) == "var":
        return m.bounds.get(x[1]) or span(m, m.once[x[1]])
    if kind(x) == "or":
        least, most, _ = zip(*(span(m, y) for y in x[1]))
        return min(least), max(most), None
    return x[1:] if kind(x) == "upto" else (x, x, None)


def depth(m):
    """The greatest, of a family or a Spec."""
    if type(m) is Spec:
        return max(map(depth, m.families))
    return max(m.bounds[x[1]][1] if x[0] == "times" else len(x[1]) for x in options(get(m.fields, "layers")))


def places(m):
    """For each layer, the layers that may stand there: lists of slots, each a list of blocks."""
    if depth(m) > LONGEST:
        raise Error(f"layers: a depth over {LONGEST} isn't offered")
    found = [[] for _ in range(depth(m))]
    for x in options(get(m.fields, "layers")):
        for own, layer in zip(found, [x[2]] * m.bounds[x[1]][1] if x[0] == "times" else x[1]):
            own += (z for y in options(layer) if (z := [[*options(slot)] for slot in y[1]]) not in own)
    return found


def is_open(x):
    return x == "private" or kind(x) in ("or", "var", "upto", "times")


def mixes(fields):
    """A model in bf16 that names Mamba2 or latent experts."""
    return get(fields, "numerics") == "bf16" and any(x[1] == "Mamba2" or get(x, "latent") != "none" for x in nodes(fields, "Mamba2", "MoE"))
