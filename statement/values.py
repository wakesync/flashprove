# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""What the languages share: catalogs, named values and types (spec/LANGUAGES.md).

A value is an int, a word (str), or a tuple that starts with its kind: real, text, file, node, list, or, var, upto, times, by_layer, tap.
"""

import hashlib
import json
import re
from collections import namedtuple
from pathlib import Path

Field = namedtuple("Field", "types default first varies optional")
Language = namedtuple("Language", "name nodes words")
BLOCKS, FORMATS = ("Attention", "MLP", "MoE", "Mamba2", "TiledMLP"), ("int", "uint", "bytes", "range")
SCHEMES = "int_transformer", "int_hybrid", "int_general", "bf16"
SHOWN = "batch_count", "places", "lengths", "program", "pairs", "renewals", "roots"
LACKING = dict(  # common names of what the prover doesn't take
    softcap="soft-capped scores or logits",
    logit_softcap="soft-capped logits",
    sinks="attention sinks",
    gate="gated attention",
    kv_lora_rank="latent attention",
    q_lora_rank="latent attention",
    MLA="latent attention",
    bidirectional="bidirectional attention",
    LayerNorm="LayerNorm",
    ALiBi="linear biases on scores",
    dt_min="a least step of Mamba2",
    xielu="this activation",
    relu="this activation",
    fp8="this number format",
)
LARGEST, DEEPEST, LONGEST, NESTED = 2**18, 32, 256, 8
NUMBER = re.compile(r"(pos|nat|big|int|[ui]\d+)(?:\[(.*)])?")
SAID = "head_dim top_k state conv latent tile chunk block".split()  # never in a file of constants
LEFT = ("left",)  # a field that the file of constants has
FIELDS = {}  # by name and keys of a constructor


class Error(Exception):
    def __str__(self):
        """A line for each reason, escaped and cut, since it may quote a stranger's file."""
        return "\n- ".join(re.sub("[^ -~]", "?", str(x)[:700]) for x in self.args)


def said(why):
    return str(why if isinstance(why, Error) else Error(why))


def digest(data):
    """H(data; 9) of spec/MACHINE.md."""
    return hashlib.blake2b(data + (b"\0\x89" if len(data) % 2 else b"\x09")).hexdigest()[:64]


def constructors(text):
    found = {}
    for name, _, rest in (line.partition(" ") for line in text.replace("\n  ", " ").strip().splitlines()):
        found[name] = {}
        for mark, key, types, default in re.findall(r"([\^~]?)(\w+): ([^;=]+?)(?: = ([\w()-]+))?(?:;|$)", rest):
            types = types.split()
            optional = default == "-"
            if default.isdigit():
                default = ("real", 1, 0) if "real" in types else int(default)
            default = False if types == ["flag"] else {"": None, "-": "none", "bytes(2)": ("node", "bytes", (("width", 2),))}.get(default, default)
            found[name][key] = Field(types, default, mark == "^", mark == "~", optional)
        known = FIELDS.setdefault((name, *found[name]), found[name])
        assert [x.default for x in known.values()] == [x.default for x in found[name].values()]
    return found


def languages():
    _, *parts = re.split(r"^\[(\w+)]\n", Path(__file__).with_name("catalog.txt").read_text(), flags=re.M)
    found = {name: constructors(text) for name, text in zip(parts[::2], parts[1::2])}
    formats, more = found.pop("formats"), dict(constraints=("final", "none", "any"), protocol=SHOWN)
    for name, nodes in found.items():
        nodes |= formats if name[:4] == "int_" or name == "constraints" else {}
        fields = [(key, f.types) for x in nodes.values() for key, f in x.items()]
        words = {x[:-1] for _, types in fields for x in types if x[-1] == "."} | {key for key, types in fields if types == ["flag"]}
        words |= {"file", *nodes, *more.get(name, ()), *["by_layer", "none"] * (name[:4] == "int_")}
        yield name, Language(name, nodes, words - {"automaton", "model", "protocol", "private"})


LANGUAGES = dict(languages())


def kind(x):
    return x[0] if type(x) is tuple else type(x).__name__


def lacking(name, otherwise, language=None):
    """The feature's name, if no scheme or only another one has it."""
    has = lambda x: name in x.words or any(name in fields for fields in x.nodes.values())
    if name in LACKING and not (language and has(language)):
        return Error(f"{name}: {LACKING[name]} can't be proved")
    if language and language.name in SCHEMES and not has(language) and any(has(LANGUAGES[x]) for x in ("real", *SCHEMES)):
        return Error(f"{name} isn't offered in {language.name}; {otherwise}")
    return Error(otherwise)


def choice(parts):
    parts = tuple(y for x in parts for y in (x[1] if kind(x) == "or" else [x]))
    if len(parts) > LONGEST:
        raise Error(f"a choice has over {LONGEST} alternatives")
    return "or", parts


def listed(parts):
    if len(parts := tuple(parts)) > LONGEST:
        raise Error(f"a list has over {LONGEST} items")
    return "list", parts


def value(x, names):
    """With named values put in and lists written out. Types come later."""

    def items(y):
        if kind(y := value(y, names)) != "list":
            raise Error("* and + take lists")
        return y[1]

    nodes, words = names.language[1:]
    match x:
        case "name", name:
            if name not in names and name not in words and name != "private":
                raise lacking(name, f"{name} is neither a word nor a name that stands above", names.language)
            bare = nodes.get(name) == {} or names.fills and name in nodes.keys() - FORMATS
            return names[name] if name in names else ("call", name, ()) if bare else name
        case "group", y:
            return value(y, names)
        case "or", parts:
            return choice(value(y, names) for y in parts)
        case "sum", parts:
            return listed(z for y in parts for z in items(y))
        case "times", count, y:
            if kind(count := value(count, names)) == "var":
                return "times", count[1], items(y)
            if kind(count) != "number" or not whole(count[1], "pos"):
                raise Error("a list is repeated by a number of at least 1, or a variable")
            return listed(min(int(count[1]), LONGEST + 1) * items(y))
        case "list", parts:
            found = ((y, value(y, names)) for y in parts)
            return listed(w for y, z in found for w in (z[1] if (y[0], kind(z)) == ("times", "list") else [z]))
        case "call", "by_layer", [(None, y)] if "by_layer" in words:
            return "by_layer", value(y, names)
        case "call", "range", [(None, low), (None, high)]:
            return value(("call", "range", [("low", low), ("high", high)]), names)
        case "call", name, args:
            if name != "private" and (name not in words or not nodes.get(name)):
                raise lacking(name, f"{name}(..) is no constructor with fields", names.language)
            flags = {key for key, f in nodes.get(name, {}).items() if f.types == ["flag"]}
            if wrong := [key for key, _ in args if key in flags]:
                raise Error(f"{name}: the flag {wrong[0]} is written alone")
            given = [(y[1], True) if not key and y[0] == "name" and y[1] in flags else (key, y) for key, y in args]
            (key, y), copied = given[0], ()
            if not key and y[0] == "name" and y[1] in names and names[y[1]][:2] == ("call", name):
                copied = tuple(z for z in names[given.pop(0)[1][1]][2] if z[0] not in dict(given))
            else:
                given[0] = key or next((k for k, f in nodes.get(name, {}).items() if f.first), None), y
            for key, y in given:
                if not key:
                    raise lacking(y[1] if y[0] == "name" else "", f"{name}: an argument lacks its name", names.language)
            return "call", name, copied + tuple((key, y is True or value(y, names)) for key, y in given)
    return x


def real(text):
    head, _, exponent = text.partition("e")
    whole, _, part = head.partition(".")
    digits = (whole + part).rstrip("0")
    return "real", int(digits.rstrip("-") or 0), int(exponent or 0) - len(part) + len(whole + part) - len(digits)


def node(name, given, names):
    fields = names.language.nodes[name]
    if len(found := dict(given)) < len(given):
        raise Error(f"{name}: a field is set twice")
    if more := [key for key in found if key not in fields]:
        raise lacking(more[0], f"{name} has no field {more[0]}; it has {', '.join(fields)}", names.language)
    fills = lambda key, f: names.fills and name not in FORMATS and fillable(key, f, names.language) and (name != "model" or f.types[0] in names.language.nodes)
    if missing := [key for key, f in fields.items() if key not in found and f.default is None and not fills(key, f)]:
        raise Error(f"{name} lacks {missing[0]}")
    found = {key: typed(found[key], f.types, f"{name}.{key}", names) if key in found else LEFT if f.default is None else f.default for key, f in fields.items()}
    bare = lambda x, key, f: kind(x) == "node" and f.types[0] == x[1] and f.default is None and fills(key, f) and not set_fields(x)
    return "node", name, tuple((key, LEFT if bare(x, key, fields[key]) else x) for key, x in found.items())


def fillable(key, f, language):
    """Whether a file of constants may have this field."""
    if (calls := {*f.types} & language.nodes.keys() - FORMATS) and not f.types[1:]:
        return f.optional or f.default is None and all(x.default is not None or fillable(y, x, language) for y, x in language.nodes[f.types[0]].items())
    return (f.default is None or f.optional) and not ({"size", "size0", "real", "|"} & {*f.types} or calls or key in SAID)


def distinct(x, place):
    if len({*x[1]}) < len(x[1]):
        raise Error(f"{place}: an entry stands twice")
    return x


def number(types):
    """The type of integers among these, and its axes if it has some."""
    return next((x.groups() for x in map(NUMBER.fullmatch, types) if x), (None, None))


def whole(text, form):
    if re.fullmatch(r"0|-?[1-9]\d*", text) and form:
        least = None if form[0] == "i" else form == "pos"
        return (least is None or int(text) >= least) and (form not in ("pos", "nat") or int(text) < 2**40)


def typed(x, types, place, names, depth=0):
    each = lambda *types: listed(typed(y, types, place, names) for y in x[1])
    size = "pos" if {"size", "var"} & {*types} else "nat" if "size0" in types else None
    (form, axes), is_model = number(types), "model" in names.language.nodes
    free = is_model and place[:6] != "model." and {"private.", "size", "size0", "|"} & {*types}
    match kind(x), x:
        case _ if types == ["layers"]:  # statement/models.py reads these.
            return x
        case "bool", _:
            return x
        case "or", _ if free:
            return distinct(choice(typed(y, types, place, names) for y in x[1]), place)
        case "str", _ if x + "." in types:
            return x
        case "number", (_, text):
            if whole(text, size or form) and (not axes or depth or is_model):
                return int(text)
            if "real" in types and text[0] != "-" and (found := real(text))[1]:
                return found
            if place == "Probe.threshold" and names.loose and ((found := real(text))[1] or text[0] != "-"):
                return found if found[1] else ("real", 0, 0)
        case "text", (_, text) if "text" in types:
            return "text", re.sub(r"\\(.)", r"\1", text[1:-1])
        case "file", _ if "file" in types or axes and not depth and "by_layer" in names.language.words:
            return x
        case "var", (_, name) if name in names.bounds:
            if size and whole(str(names.bounds[name][0]), size):
                return x
        case "var", (_, name) if free and not depth:
            names.read(name, types, place)
            return x
        case "upto", (_, least, *_) if size and "var" not in types and whole(str(least), size):
            return x
        case "tap", (_, n) if "tap" in types and n < 2**40:
            return x
        case "by_layer", (_, y) if not (size or depth or place.partition(".")[0] in FORMATS) and (public := [z for z in types if z in ("fmt", "range") or NUMBER.fullmatch(z) or z[-1] == "." and z != "private."]):
            if kind(y) == "list":
                return "by_layer", listed(z if z == "none" else typed(z, public, place, names, -1) for z in y[1])
            if kind(y) == "file" and form:
                return x
        case "call", (_, name, args):
            name = "automaton" if name == "private" else name
            if name in types and name != "int" or "fmt" in types and name in FORMATS[:3]:
                return node(name, args, names)
        case "list", _ if axes and depth < NESTED:
            return listed(typed(y, [f"{form}[{axes}]"], place, names, max(depth, 0) + 1) for y in x[1])
        case "list", _ if "taps" in types and x[1]:
            return distinct(each("tap", "final."), place)
        case "list", _ if "shown" in types:
            return distinct(each(*(word + "." for word in SHOWN)), place)
        case "list", _ if own := dict(levels=("nat", "any."), keys=("Key",) * bool(x[1]), fmts=("fmt",)).get(types[0]):
            return each(*own)
    if "taps" in types and (x == "final" or kind(x) == "tap"):
        return typed(("list", (x,)), types, place, names)
    wanted = ", ".join(dict(automaton="private(..)", fmt="a format").get(y, y.strip(".")) for y in types if y != "|")
    raise Error(f"{place} takes {wanted}, not {brief(x)}")


def brief(x):
    words = {"or": "a choice", "list": "this list", "times": "a repetition by a variable", "upto": "private <= B"}
    words |= {"by_layer": "by_layer(..)", "file": "a file"}
    return words.get(kind(x)) or (f"{x[1]}{'(..)' * (x[0] == 'call')}"[:40] if type(x) is tuple else str(x))


def inner(x):
    match x:
        case ("node" | "call"), _, fields:
            return [y for _, y in fields]
        case ("list" | "or"), found:
            return found
        case ("times", _, y) | ("by_layer", y):
            return [y]
    return ()


def parts(x, closed=()):
    """The value and all within it, but for constructors of these names."""
    yield x
    for y in () if kind(x) == "node" and x[1] in closed else inner(x):
        yield from parts(y, closed)


def mapped(f, x, closed=()):
    """From the inside out."""
    match x:
        case "node", name, fields if name not in closed:
            x = "node", name, tuple((key, mapped(f, y, closed)) for key, y in fields)
        case ("list" | "or") as word, found:
            x = word, tuple(mapped(f, y, closed) for y in found)
        case "times", name, y:
            x = "times", name, mapped(f, y, closed)
        case "by_layer", y:
            x = "by_layer", mapped(f, y, closed)
    return f(x)


def weight(x, known):
    """The number of values in it, before types."""
    if id(x) not in known:
        known[id(x)] = x, 1 + sum(weight(y, known) for y in (x[2] if kind(x) == "times" else inner(x)))
    return known[id(x)][1]


def small(x, names):
    if weight(x := value(x, names), {}) > LARGEST:
        raise Error("a value is too large when it is written out")
    return x


class Names(dict):
    """It has the language and the variables, and notes which names are read."""

    def __init__(self, language, loose=False):
        self.language, self.loose, self.unread = LANGUAGES[language], loose, set()
        self.bounds, self.once, self.values, self.fills = {}, {}, {}, False

    def __getitem__(self, name):
        self.unread.discard(name)
        return super().__getitem__(name)

    def bind(self, name, x):
        if name in self or name in self.language.words:
            raise Error(f"{name} is a word of the language, or is bound twice")
        self[name] = x
        self.unread.add(name)

    def read(self, name, types, place):
        """A variable with a value takes its type from the field that reads it."""
        if name not in self.values:
            self.values[name] = place, types, typed(self.once[name], types, place, self)
        if self.values[name][:2] != (place, types):
            raise Error(f"{name} is read by {self.values[name][0]}, and so by no other field")


def get(x, key):
    return dict(x[2])[key]


def fields_of(x):
    return FIELDS[x[1], *(key for key, _ in x[2])]


def set_fields(x):
    return [(key, y) for key, y in x[2] if y not in (LEFT, fields_of(x)[key].default)]


def changed(x, **fields):
    return *x[:2], tuple((dict(x[2]) | fields).items())


def filed(numbers):
    """The bytes of an array of integers, and their digest."""
    return (x := json.dumps(numbers, separators=(",", ":")).encode()), digest(x)


def unfiled(data):
    depth = lambda x: type(x) is list and 1 + max(map(depth, x), default=0)
    if re.fullmatch(rb"\[[][,\d-]*", data) and not re.search(rb"\d{41}|\[{9}", data):
        try:
            if filed(found := json.loads(data))[0] == data and depth(found) <= NESTED:
                return found
        except (ValueError, RecursionError):
            pass
    raise Error("a file of numbers is one array of integers in JSON, without spaces")
