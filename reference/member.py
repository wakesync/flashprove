# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The member of a spec that an opening holds: the text with all private values put in.

A construct is a dict of its fields, with its name under "is" and its weights under "W". What nothing reads stays as in the text.
"""

import json
from fractions import Fraction
from importlib import import_module
from pathlib import Path

import numpy as np

import own  # It writes through no link.
from reference import held
from reference.int_transformer import seeds
from statement import spec
from statement.spec import get

FAMILIES = dict(ints="int_transformer", super="int_hybrid", wide="int_general")


def same(a, b):
    if dict in (type(a), type(b)):
        return type(a) is type(b) and a.keys() == b.keys() and all(same(a[key], b[key]) for key in a)
    return a == b if str in (type(a), type(b)) else np.shape(a) in ((), np.shape(b)) and bool(np.all(np.equal(a, b)))


def resolved(rope):
    a, *others = {*map(int, rope["amplitude"])}
    return rope | dict(theta="none", scaling="none") | ({} if others or a % 2**31 else dict(amplitude=a >> 31))


class Fill:
    """Each step gives the ways to read a value of the text as the committed one (None if there is none), with the variables' values."""

    def __init__(self, s, family):
        self.s, self.family, self.why = s, family, (0, "")

    def no(self, path):
        self.why = max(self.why, (len(path), " ".join(map(str, path))))
        return []

    def along(self, steps, known, path):
        found = [([], known)]
        for key, p, x, read in steps:
            found = [([*done, y], k) for done, own in found for y, k in read(p, x, own, [*path, key])]
        return found

    def any(self, options, x, known, path, read):
        found = []
        for p in options:
            found += (own := read(p, x, known, path))
            if any(len(k) == len(known) for _, k in own):  # Others would only bind more.
                break
        return found

    def size(self, least, most, step, x, known, path):
        return [(least if x is None else x, known)] if x is None or least <= x <= most and x % step == 0 else self.no(path)

    def value(self, p, x, known, path):
        match p:
            case list():
                if x is None:
                    return [([y for z in p for y, _ in self.value(z, x, known, path)] if any(type(z) is tuple for z in p) else p, known)]
            case "private":
                return [(p if x is None else x, known)]
            case "or", inner:
                return self.any(inner, x, known, path, self.value)
            case "upto", *bounds:
                return self.size(*bounds, x, known, path)
            case "var", name:
                if bounds := self.family.bounds.get(name):
                    found = self.size(*bounds, x, known, path)
                else:
                    found = self.value(spec.placed(self.family.once[name], None, self.s, self.family), x, known, path)
                if x is None:
                    return [(known.get(name, y), k) for y, k in found]
                return [(y, k | {name: y}) for y, k in found if same(k.get(name, y), y)] or self.no(path)
            case "node", name, fields:
                if x is not None and (type(x) is not dict or x["is"] != name):
                    return self.no(path)
                own, unread = x or {}, {"rotation": "none", "amplitude": int} if name == "RoPE" else {}
                assert own.keys() <= {"is", *dict(fields)}
                steps = [(key, q, None if unread.get(key) in (q, type(q)) else own.get(key), self.value) for key, q in fields]
                found = [({"is": name} | dict(zip(dict(fields), y)), k) for y, k in self.along(steps, known, path)]
                if x and "theta" in dict(fields):
                    found = [(y | resolved(x), k) for y, k in found if all(map(same, seeds(y), (x["rotation"], x["amplitude"])))] or self.no(path)
                return found
            case "real", m, e:
                return [(f"{m}e{e}", known)]
        return [(p if x is None else x, known)] if x is None or same(p, x) else self.no(path)

    def layer(self, p, x, known, path):
        if p[0] == "or":
            return self.any(p[1], x, known, path, self.layer)
        if x and len(x) != len(p[1]):
            return self.no(path)
        return self.along([(j, spec.placed(q, path[1], self.s, self.family), x and x[j], self.value) for j, q in enumerate(p[1])], known, path)

    def layers(self, p, x, known, path):
        if p[0] == "or":
            return self.any(p[1], x, known, path, self.layers)
        if p[0] == "times":
            return [y for n, k in self.value(("var", p[1]), len(x), known, path) for y in self.layers(("list", n * [p[2]]), x, k, path)]
        if x is not None and len(x) != len(p[1]):
            return self.no(path)
        return self.along([(i, q, x and x[i], self.layer) for i, q in enumerate(p[1])], known, path)

    def used_tokens(self, p, x, known, path):
        n = get(self.family.fields, "vocab")
        return self.value(p if p == "private" else [int(i >= (n if p == "all" else p)) for i in range(n)], x, known, path)

    def model(self, x):
        fields = dict(self.family.fields[2])
        steps = [(key, p, x.get(key), getattr(self, key)) if hasattr(self, key) else (key, spec.placed(p, None, self.s, self.family), x.get(key), self.value) for key, p in fields.items()]
        if not (found := self.along(steps, {}, [])):
            raise ValueError(f"the commitment differs from the text at {self.why[1]}")
        own = x | dict(zip(fields, found[0][0]))
        return {"is": own.pop("numerics"), "depth": spec.depth(self.s), "unused": np.array(own.pop("used_tokens"))} | own


def member(s, opening):
    if get(first := s.families[0].fields, "numerics") == "bf16":
        return import_module("reference.bf16").member(s, opening)
    if dict(first[2]).get("range_check") == "keygen":
        return held.weighted(Fill(s, s.families[0]).model({}), opening)
    scheme, reasons = FAMILIES[opening.family()], []
    for family in (x for x in s.families if get(x.fields, "numerics") == scheme):
        try:
            return held.weighted(Fill(s, family).model(getattr(held, scheme)(opening, get(first, "vocab"))), opening)
        except ValueError as why:
            reasons.append(str(why))
    raise ValueError("; ".join(reasons) or f"the commitment holds a model in {scheme}")


def run(m, tokens):
    if len(tokens) > m["context"]:
        raise ValueError("the text is longer than the context")
    return import_module("reference." + m["is"]).run(m, tokens)


def written(m, path):
    """As JSON, with its large arrays in a file beside it. Arrays of uint16 are words of bf16."""
    with open(numbers := Path(path).with_suffix(".numbers"), "wb") as file:

        def plain(x):
            if isinstance(x, Fraction):
                return f"{x.numerator}/{x.denominator}"
            if not np.ndim(x := x.whole() if hasattr(x, "whole") else x):
                return x.item()
            if x.dtype == object or x.size < 64 and x.dtype != np.uint16:
                return x.tolist()
            if x.dtype not in (np.int8, np.uint16):
                most = max(int(x.max(initial=0)), -1 - int(x.min(initial=0)))
                x = x.astype(f"<i{next(n for n in (1, 2, 4, 8) if most < 2 ** (8 * n - 1))}")
            first = file.tell()
            np.ascontiguousarray(x).tofile(file)
            return dict(file=numbers.name, first=first, type=x.dtype.str[1:], shape=x.shape)

        Path(path).write_text(json.dumps(m, default=plain))
