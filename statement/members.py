# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Whether a model's text is a member of a class (spec/MODELS.md, Membership)."""

import sys
from functools import cache

from statement import budgets, constants, spec
from statement.spec import Error, changed, get, kind, mapped, nodes, parts, shown


def frozen(x):
    return ("list", tuple(map(frozen, x))) if type(x) is list else x


@cache
def turn(theta, scaling):
    """Of each pair, the integers nearest to 2^46 cos and sin."""
    from statement.turns import FINE, frequencies, turned_by

    real = lambda x: float("{1}e{2}".format(*x)) if type(x) is tuple else x
    keys = "factor", "low_frequency", "high_frequency", "original_context"
    more = {} if scaling == "none" else {"scaling": {"kind": "llama3"} | {key: real(x) for key, (_, x) in zip(keys, scaling[2])}}
    found = turned_by(tuple(frequencies({"base": real(theta)} | more)), 32)[1]
    return frozen((found + (1 << FINE - 47) >> FINE - 46).tolist())


def resolved(x, layer, s):
    """With files and this layer's entries put in, and angles in one form."""

    def plain(y):
        if kind(y) != "node" or dict(y[2]).get("table") != "recurrence" or "theta" not in dict(y[2]):
            return y
        if (theta := get(y, "theta")) != "none":
            y = changed(y, theta="none", rotation=turn(theta, get(y, "scaling")), scaling="none")
        return changed(y, amplitude=frozen([a << 31] * 64)) if type(a := get(y, "amplitude")) is int else y

    return mapped(lambda y: plain(frozen(y)), spec.at(x, layer, s))


class Match:
    """Gives the values of the family's variables that are left, and keeps the mismatch that came last in the member."""

    def __init__(self, family, s, member):
        self.family, self.s, self.member, self.why = family, s, member, ([], "")

    def no(self, path, p, x):
        said = lambda y: f"{len(y[1])} items" if kind(y) == "list" else "a variable" if kind(y) == "own" else shown(y)[:60]
        place = "".join(f"[{y}]" if type(y) is int else f".{y}" for _, y in path)[1:]
        self.why = max(self.why, ([i for i, _ in path], f"{place}: {said(x)}, where {said(p)} is due"), key=lambda y: y[0])
        return set()

    def along(self, pairs, path, known):
        for i, (key, p, x) in enumerate(pairs):
            known = known and self.run(p, x, [*path, (i, key)], known)
            if len(known) > 10**4:
                raise Error("too many values of the variables are left open")
        return known

    def bound(self, name, x, known):
        return {k | {(name, x)} for k in known if dict(k).get(name, x) == x}

    def size(self, name, n, known):
        least, most, step = self.family.bounds[name]
        return self.bound(name, n, known) if least <= n <= most and n % step == 0 else set()

    def run(self, p, x, path, known):
        layer = path[1][1] if path[0][1] == "layers" and path[1:] else None
        value = self.member.families[0].once[x[1]] if kind(x) == "own" else x
        match p:
            case "private" if any(kind(y) in ("str", "node") and y not in (p, "all") for y in parts(value if kind(x) != "by_layer" or x[1][0] == "file" else x[1][1][layer])):
                pass
            case _ if p in ("private", x):
                return known
            case "or", inner:
                return set().union(*(self.run(q, x, path, known) for q in inner))
            case "var", name if name in self.family.bounds:
                taken = [n for k in known for key, n in k if key == name]
                return self.size(name, x, known) or self.no(path, min(taken, default=("upto", *self.family.bounds[name])), x)
            case "var", name if "private" not in parts(x):
                if not (known := self.run(self.family.once[name], value, path, known)):
                    return known
                return self.bound(name, resolved(x, layer, self.member), known) or self.no(path, "one value for the model", x)
            case "var", _:
                return self.no(path, "one value for the model", x)
            case "upto", least, most, step if least <= x <= most and x % step == 0:
                return known
            case "times", name, q:
                known = self.size(name, len(x[1]), known) or self.no(path, ("upto", *self.family.bounds[name]), x)
                return self.along([(i, q, y) for i, y in enumerate(x[1])], path, known)
            case "node", name, _ if kind(value) == "node" and value[1] == name:
                if name == "RoPE":
                    p, value = resolved(p, layer, self.s), resolved(value, layer, self.member)
                return self.along([(key, q, get(value, key)) for key, q in p[2]], path, known)
            case "list", inner if len(path) < 3:
                if len(inner) == len(x[1]):
                    return self.along([(i, *pair) for i, pair in enumerate(zip(inner, x[1]))], path, known)
            case _ if x != "private" and resolved(p, layer, self.s) == resolved(x, layer, self.member):
                return known
        return self.no(path, p, x)


def rules(own):
    """Those of blocks on sizes, each with the words for its failure."""
    scheme, framed = get(own, "numerics"), dict(own[2]).get("range_check") != "keygen"
    step, most = dict(int_hybrid=(4, 16), int_general=(1, 1)).get(scheme, (1, 16 if framed and scheme != "bf16" else 2**40))
    for x in nodes(own, "Attention"):
        heads, keys = get(x, "heads"), get(x, "kv_heads")
        free = dict(x[2]).get("kv_map") == "private"
        yield free or heads % (step * keys) == 0 and heads <= most * keys, f"heads / kv_heads is a multiple of {step}" + f" up to {most}" * (most < 99)
    for x in nodes(own, "Mamba2"):
        yield get(x, "heads") % (2 * get(x, "groups")) == 0 and get(x, "heads") <= 16 * get(x, "groups"), "Mamba2's heads / groups is even, up to 16"
    for x in nodes(own, "MoE", "TiledMLP"):
        yield get(x, "top_k") <= get(x, "experts"), "top_k is at most experts"
    for x in nodes(own, "TiledMLP"):
        yield not get(x, "top_k") or get(x, "experts") >= get(get(x, "router"), "max_top_k"), "experts are at least max_top_k"
        yield budgets.parted(128 * get(x, "dense_tiles")), "dense_tiles is p g, with p up to 4 and g up to 64"
    for x in nodes(own, "MLP") * (framed and scheme == "int_transformer"):
        yield budgets.parted(get(x, "hidden")), "hidden is 128 p g, with p up to 4 and g up to 64"


def marked(x):
    """A member's variables, apart from the family's."""
    return mapped(lambda y: ("own", y[1]) if kind(y) == "var" else y, x)


def fits_family(member, family, s):
    """The least values of the sizes, or why there are none."""
    own = marked(member.families[0].fields)
    if get(own, "numerics") != get(family.fields, "numerics"):
        return f"numerics: {get(own, 'numerics')}, where {get(family.fields, 'numerics')} is due"
    if member.families[0].variants * (not member.prove) != family.variants * (not s.prove):
        return "the variants differ"
    found = (match := Match(family, s, member)).along([(key, p, get(own, key)) for key, p in family.fields[2]], [], {frozenset()})
    if not found:
        return match.why[1]
    read = lambda x, i: spec.at(x, i, member) if kind(x) == "by_layer" and (x[1][0] == "list" or x[1][1] in member.files) else x
    own = changed(own, layers=("list", tuple(mapped(lambda x: read(x, i), y) for i, y in enumerate(get(own, "layers")[1]))))
    if why := next((why for holds, why in rules(own) if not holds), None) or budgets.misfit(own, spec.depth(s), family.requires + s.requires):
        return why
    least = min([dict(k).get(name, -1) for name in family.bounds] for k in found)
    return {name: n for name, n in zip(family.bounds, least) if n >= 0}


def is_closed(member):
    own = member.families[0]
    return not (member.union or own.bounds or any(kind(y) in ("or", "upto") for x in (own.fields, *own.once.values()) for y in parts(x)))


def fits(member, s):
    """The number of the family, from 1, and the values; or nothing and the reason for each family."""
    if not is_closed(member):
        raise Error("a member is one model without private sizes, choices or depth")
    if lacks := [*filter(None, map(constants.named, (*member.families, *s.families)))]:
        raise Error(f"the file 0x{lacks[0]} is missing")
    reasons = []
    for number, family in enumerate(s.families, 1):
        if type(found := fits_family(member, family, s)) is dict:
            return number, found
        reasons.append(found)
    return None, reasons


def is_source(s):
    return get(s.families[0].fields, "numerics") == "real"


def tried(member, s):
    """For each family the values or the reason, and of a source what is left to its numbers and what no converter takes."""
    from statement.sources import member_of

    fits(member, s._replace(families=[*filter(constants.named, s.families)]))
    for family in s.families:
        try:
            own, notes, lacks = member_of(member, family, s) if is_source(member) else (member, [], [])
            yield fits_family(own, family, s), own, notes, lacks
        except Error as why:
            yield str(why), None, [], []


def converted(member, s):
    """The member's text in the first family that it fits and a converter serves, with the notes."""
    found = [*tried(member, s)]
    if own := next((x for x in found if type(x[0]) is dict and not x[3]), None):
        return own[1:3]
    raise Error(*(x if type(x) is str else f"no converter takes {lacks[0]}" for x, *_, lacks in found))


def admitted(member_path, model_path):
    """The text for run/setup.py --member."""
    from statement import schemes
    from statement.specified import FAULTS, load

    try:
        is_source(own := load(member_path, member=True)) or schemes.check(own, True)
        _, notes = converted(own, load(model_path))
        print(*(x for x in notes if x.startswith("inexact")), sep="\n", file=sys.stderr)
        return spec.canonical(own)
    except FAULTS as why:
        sys.exit(f"NO: this is no member of the keys' model\n- {spec.said(why)}")


def told(member_path, model_path, beside=()):
    from statement import schemes
    from statement.specified import load

    own, (s, names) = load(member_path, member=True, beside=beside), load(model_path, True, beside=beside)
    is_source(own) or schemes.check(own, True, lenient=True)
    found = [*zip(names, tried(own, s))]
    if not (fit := [(x, y) for x, y in found if type(y[0]) is dict]):
        sys.exit(print("no", *(f"{x[0]}, {y[0]}" for x, y in found), sep="\n- ") or 1)
    (name, known, _), (values, *_) = fit[0]
    print(f"yes: {name}", *(f"{known[x]} = {n}" for x, n in values.items()), sep=", ")
    if is_source(own):
        (name, *_), (*_, notes, lacks) = min(fit, key=lambda x: bool(x[1][3]))
        print(f"No converter takes {lacks[0]}." if lacks else f"It is converted for {name}, if that converter reads the checkpoint's type (guide/your-model.md). Left to the numbers: {'; '.join(notes) or 'nothing'}.")
