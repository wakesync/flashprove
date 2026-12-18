# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A value at its place: files, by_layer and bare integers are put in (spec/MODELS.md)."""

from math import prod

from statement.values import Error, fields_of, get, kind, number

GROUP, LOW, PLANES = 128, 27, 43
SIZES = "heads", "kv_heads", "experts", "max_top_k", "dense_tiles", "expert_tiles"  # fields that are axes


class Missing(Error):
    pass


def at(x, layer, s):
    """Arrays become lists. The layer is None outside layers."""
    match x:
        case "node", name, fields:
            return "node", name, tuple((key, at(y, layer, s)) for key, y in fields)
        case "or", inner:
            return "or", tuple(at(y, layer, s) for y in inner)
        case "list", inner:
            return [at(y, layer, s) for y in inner]
        case "file", own:
            if own not in s.files:
                raise Missing(f"the file 0x{own} is missing")
            return s.files[own]
        case "by_layer", y:
            if layer >= len(found := at(y, layer, s)) or found[layer] == ("none" if y[0] == "list" else []):
                raise Error(f"by_layer has no entry for layer {layer}")
            return found[layer]
    return x


def axes_of(x, key, known):
    """Those that the constructor adds."""
    own = {key: y for key, y in x[2] if key in SIZES}
    times = lambda y, a, b: y * a // b if type(y) is int else y
    match x[1]:
        case "MLP":
            own["tiles"] = times(get(x, "hidden"), 1, GROUP)
        case "Mamba2":
            own["channels"] = times(own["heads"], get(x, "head_dim"), 1)
        case "piecewise_bits" if "dense_tiles" in known:
            own |= dict(tiles=known["dense_tiles" if key == "act" else "expert_tiles"], planes=PLANES)
    return known | own


def shaped(x, form, axes, sizes):
    """Whether it has this type."""
    if not axes:
        bits = int(form[1:]) - (form[0] == "i") if form[1:].isdigit() else 40 if form in ("pos", "nat") else 140
        return type(x) is int and (-(2**bits) if form[0] == "i" else form == "pos") <= x < 2**bits
    if axes[0] == "curve":
        n = sizes["curve"]
        return type(x) is list and len(x) == 5 and type(x[0]) is int and all(
            shaped(y, form, ["_"], sizes) and len(y) in due for y, due in zip(x[1:], (range(2, min(x[0], 5) + 4), [n], [n], [n]))
        )
    return type(x) is list and sizes.get(axes[0]) in (None, len(x)) and all(shaped(y, form, axes[1:], sizes) for y in x)


def placed(x, layer, s, family=None, lenient=False):
    """The same, held to types and axes. A bare integer fills its array if the axes are public. If lenient, missing files stay."""
    own = dict((family or s.families[0]).fields[2])

    def walk(x, key, sizes):
        if kind(x) == "or":
            return "or", tuple(walk(y, key, sizes) for y in x[1])
        if kind(x) != "node":
            return at(x, layer, s)
        sizes, found = axes_of(x, key, sizes), {}
        for key, y in x[2]:
            form, axes = number(fields_of(x)[key].types)
            try:
                found[key] = y = walk(y, key, sizes)
            except Missing:
                if not lenient:
                    raise
                found[key] = y
            axes = [z for z in (axes or "").split(",") if z and (z, layer) != ("terms", None) and (key, type(y)) != ("amplitude", int)]
            held = lambda z: array(z, f"{x[1]}.{key}", form, axes, sizes) if form and type(z) in (int, list) else z
            found[key] = ("or", tuple(map(held, y[1]))) if kind(y) == "or" else held(y)
            if key == "steps" and type(y) is list:
                sizes |= dict(curve=1 + (bits := sum(b for b, _ in y)), planes=LOW + bits + 2)
        return *x[:2], tuple(found.items())

    def array(x, place, form, axes, sizes):
        sizes = {z: int(z) if z.isdigit() else sizes.get(z) for z in axes}
        public = all(type(z) is not tuple for z in sizes.values())
        if type(x) is int and None not in sizes.values() and "curve" not in axes:
            if prod(sizes[z] for z in axes * public) >> 22:
                raise Error(f"{place}: an array of this size isn't offered")
            for z in reversed(axes := axes * public):
                x = [x] * sizes[z]
        elif not public:
            raise Error(f"{place}: an array wants public sizes on its axes {', '.join(axes)}")
        if not shaped(x, form, axes, sizes):
            said = ", ".join(str(sizes[z] or z) for z in axes)
            raise Error(f"{place}{f' in layer {layer}' * (layer is not None)} doesn't have the type {form}{f'[{said}]' * bool(axes)}")
        return x

    return walk(x, None, dict(d_model=own["d_model"], terms=8))
