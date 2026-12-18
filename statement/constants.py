# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The file of constants, which has the fields that a model's text leaves out (spec/MODELS.md)."""

import json
import re
from collections import defaultdict

from statement.models import depth, places
from statement.syntax import Parser, models_text, shown
from statement.values import BLOCKS, FORMATS, LEFT, NESTED, Error, Names, changed, digest, fillable, filed, get, kind, mapped, node, typed, value

SHORT = 256  # Longer arrays are held like files.


def written(entries):
    """Its bytes and digest."""
    return (x := json.dumps(entries, separators=(",", ":"), sort_keys=True).encode()), digest(x)


def read(data):
    plain = lambda x, n=0: n < NESTED and all(plain(y, n + 1) for y in x) if type(x) is list else type(x) is int or type(x) is str and re.fullmatch(r"[a-z0-9_(), -]+", x)
    try:
        if not re.search(rb"\d{41}|\\", data) and type(found := json.loads(data)) is dict and all(map(plain, found.values())) and written(found)[0] == data:
            return found
    except (ValueError, RecursionError):
        pass
    raise Error("a file of constants is one object in JSON, with sorted keys and without spaces, of integers, words and lists")


def leaves(x):
    return [z for y in x for z in leaves(y)] if type(x) is list else [x]


class Filling:
    def __init__(self, m, entries, files):
        self.names, self.entries, self.files, self.read = Names(get(m.fields, "numerics")), entries, files, defaultdict(set)
        self.bare = Names(get(m.fields, "numerics"))
        self.bare.fills, self.known, self.hides = True, {}, get(m.fields, "scales") == "private"

    def raw(self, x):
        if type(x) is not str:
            return ("list", tuple(map(self.raw, x))) if type(x) is list else ("number", str(x))
        found = value((text := Parser(x)).atom(), self.names)
        if text.sees("end") and (found == x or found[:2] in (("call", y) for y in FORMATS) and shown(node(found[1], found[2], self.names)) == x):
            return found
        raise Error(f"constants: {x[:40]} is no word or format, as it is printed")

    def entry(self, key, types, place):
        if key not in self.known:
            x, by_layer = self.entries[key], key[-1] == "]"
            if by_layer and (type(x) is not list or {"none", "private"} & {*leaves(x)}):
                raise Error(f"constants: {key} takes a list of public entries")
            if type(x) is list and len(json.dumps(x)) > SHORT and all(type(y) is int for y in leaves(x)):
                found = "file", filed(x)[1]
                self.files[found[1]] = x
            else:
                found = ("list", tuple("none" if y == [] else self.raw(y) for y in x)) if by_layer else self.raw(x)
            self.known[key] = ("by_layer", found) if by_layer else found
        return typed(self.known[key], types, place, self.names)

    def walk(self, x, path, layers):
        if kind(x) == "or":
            return "or", tuple(self.walk(y, path, layers) for y in x[1])
        if kind(x) != "node":
            return x
        found, language = {}, self.names.language
        for (key, y), f in zip(x[2], language.nodes[x[1]].values()):
            at = f"{path}.{key}"
            keys = [z for z in (at, at + "[]") if z in self.entries]
            if y == LEFT or f.optional and y == "none" and fillable(key, f, language) and (keys or any(z.startswith(at + ".") for z in self.entries)):
                if f.types[0] in language.nodes.keys() - FORMATS:
                    y = node(f.types[0], (), self.bare)
                elif len(keys) != 1 or keys != [at] and layers is None:
                    raise Error(f"constants: {at} is due, once" + ", and not by layer" * (layers is None))
                else:
                    self.read[keys[0]] |= layers or set()
                    if self.hides and "private." in f.types and type(self.entries[keys[0]]) is not str:
                        raise Error(f"constants: beside scales = private, public numbers for {at} stand in the text")
                    y = self.entry(keys[0], f.types, f"{x[1]}.{key}")
            found[key] = self.walk(y, at, layers)
        return *x[:2], tuple(found.items())


def family(m, entries, files):
    own, where = Filling(m, entries, files), defaultdict(set)
    for i, forms in enumerate(places(m)):
        [where[x].add(i) for form in forms for slot in form for x in slot]
    blocks = {x: own.walk(x, x[1], layers) for x, layers in where.items()}
    ends = {key: get(m.fields, key) for key in ("embedding", "head")}
    ends = {key: own.walk(node(key.title(), (), own.bare) if x == LEFT else x, key.title(), None) for key, x in ends.items()}
    if unread := sorted(entries.keys() - own.read.keys()):
        raise Error(f"constants: nothing reads {unread[0][:60]}; a text with other blocks wants a file of its own")
    for key in (x for x in entries if x[-1] == "]"):
        if [i for i, x in enumerate(entries[key]) if x != []] != sorted(own.read[key]) or len(entries[key]) != depth(m):
            raise Error(f"constants: {key} has an entry for each layer, which is [] just where nothing reads it")
    if ("private" in leaves([*entries.values()])) != (get(m.fields, "scales") == "private"):
        raise Error("scales = private is written just if the file of constants has private")
    layers = mapped(lambda x: blocks.get(x, x), get(m.fields, "layers"), BLOCKS)
    return m._replace(fields=changed(m.fields, constants="none", scales="public", layers=layers, **ends))


def named(m):
    return (x := dict(m.fields[2]).get("constants", "none")) != "none" and x[1]


def filled(s):
    """With all fields, if it has the files. It keeps the text as written."""
    if not any(names := [*map(named, s.families)]) or not {*filter(None, names)} <= s.files.keys():
        return s
    if any(type(s.files[x]) is not dict for x in filter(None, names)):
        raise Error("a file of constants serves as nothing else")
    files = dict(s.files)
    families = [family(m, files[x], files) if x else m for m, x in zip(s.families, names)]
    return s._replace(families=families, files=files, written=(families, s.requires, models_text(s)))
