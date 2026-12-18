# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The surface of the languages: from text to trees without types, and from values to the canonical form (spec/LANGUAGES.md).

Trees have the kinds number, text, file, name, call, list, group, or, sum, times, upto, tap, bounds, once, require, variant. No other file knows how they are written.
"""

import re

from statement.values import BLOCKS, DEEPEST, FORMATS, LARGEST, Error, kind, mapped, parts, set_fields

KEYWORDS = "model constraints protocol for private layer flag and or not require step variant prove".split()
TOKEN = re.compile(
    r'[ \n]+|#.*|(?P<digest>0x[0-9a-f]{64})(?![\w.])|(?P<number>-?(0|[1-9]\d*)(\.\d+)?(e-?(0|[1-9]\d?))?)(?![\w.])'
    r'|(?P<name>[A-Za-z]\w*)|(?P<text>"([^"\\\n]|\\["\\])*")|(?P<sign><=|[{}()\[\]=|+*,.])',
    re.A,
)


class Parser:
    def __init__(self, source):
        if len(source) > LARGEST or re.search(r"[^\n -~]", source):
            raise Error(f"a file has at most {LARGEST:,} bytes of printable ASCII and line feeds")
        self.tokens, at, self.at, self.depth, self.files = [], 0, 0, 0, {}
        while at < len(source):
            line = source.count("\n", 0, at) + 1 if not (found := TOKEN.match(source, at)) else 0
            if line or found.lastgroup == "number" and len(found[0].removeprefix("-")) > 40:
                raise Error(f"line {source.count(chr(10), 0, at) + 1}: can't read {source[at:at + 20].split()[0]}")
            if found.lastgroup:
                word = found.lastgroup == "sign" or found.lastgroup == "name" and found[0] in KEYWORDS
                self.tokens.append((found[0] if word else found.lastgroup, found[0], at))
            at = found.end()
        self.source = source
        self.tokens.append(("end", "the end", at))

    def sees(self, *kinds):
        return tuple(x[0] for x in self.tokens[self.at : self.at + len(kinds)]) == kinds

    def skip(self, *kinds):
        self.at += len(kinds) * (seen := self.sees(*kinds))
        return seen

    def take(self, wanted):
        found, text, at = self.tokens[self.at]
        if found != ("number" if wanted == "nat" else wanted) or wanted == "nat" and not text.isdigit():
            raise Error(f"line {self.source.count(chr(10), 0, at) + 1}: {wanted} is due, not {text[:40]}")
        self.at += 1
        return text

    def within(self, read, close=None):
        self.depth += 1
        if self.depth > DEEPEST:
            raise Error(f"the text nests deeper than {DEEPEST}")
        found = read()
        close and self.take(close)
        self.depth -= 1
        return found

    def several(self, read, sign):
        found = [read()]
        while self.skip(sign):
            found.append(read())
        return found

    def expr(self):
        def joined(name, parts):
            return (name, parts) if parts[1:] else parts[0]

        return joined("or", self.several(lambda: joined("sum", self.several(self.rep, "+")), "|"))

    def rep(self):
        if self.sees("number", "*") or self.sees("name", "*"):
            count = ("name", self.take("name")) if self.sees("name") else ("number", self.take("nat"))
            return self.take("*") and ("times", count, self.atom())
        return self.atom()

    def arg(self):
        word = next((x for x in ("name", "model", "flag") if self.sees(x, "=")), None)
        return word and (self.take(word), self.take("="))[0], self.expr()

    def atom(self):
        if self.skip("["):
            return "list", self.within(lambda: [] if self.sees("]") else self.several(self.expr, ","), "]")
        if self.skip("("):
            return "group", self.within(self.expr, ")")
        if self.sees("private", "<=") or self.sees("private", "number", "<="):
            return self.take("private") and ("upto", *self.bounds(None if self.sees("<=") else int(self.take("nat"))))
        if self.skip("layer"):
            found = [self.take(x) for x in ("[", "nat", "]", ".", "name")]
            if found[4] != "input":
                raise Error(f"layer[{found[1]}].{found[4]}: taps inside a layer can't be proved")
            return "tap", int(found[1])
        for word in "number", "text":
            if self.sees(word):
                return word, self.take(word)
        name = self.take(next((x for x in ("private", "flag") if self.sees(x)), "name"))
        if name == "file" and self.skip("("):
            own = self.sees("text") and (self.take("text")[1:-1], self.take(","))[0]
            if own is not False and not re.fullmatch(r"\w[\w.-]*", own, re.A):
                raise Error("a file's name has letters, digits, dots and dashes")
            found = self.take("digest")[2:]
            self.files[found] = own or found
            return self.take(")") and ("file", found)
        if name != "flag" and self.skip("("):
            return "call", name, self.within(lambda: self.several(self.arg, ","), ")")
        return "name", name

    def bounds(self, least):
        most = self.take("<=") and int(self.take("nat"))
        step = int(self.take("nat")) if self.skip("step") else 1
        least = step if least is None else least
        if not (0 < step and least <= most < 2**40 and least % step == most % step == 0):
            raise Error(f"private {least} <= {most} step {step}: the bounds are multiples of the step, in order and under 2^40")
        return least, most, step

    def formula(self, words=("or", "and")):
        if words:
            first, *more = self.several(lambda: self.formula(words[1:]), words[0])
            for x in more:
                first = words[0], first, x
            return first
        if self.skip("not"):
            return "not", self.within(lambda: self.formula(()))
        return self.within(self.formula, ")") if self.skip("(") else self.take("name")

    def items(self, part):
        self.take("{")
        while not self.skip("}"):
            if part == "union" or part == "model" and self.sees("require"):
                yield self.take("require"), ("require", self.atom())
            elif part == "model" and self.skip("variant"):
                yield self.take("name"), ("variant", [*self.items("variant")])
            elif part == "model" and self.skip("private"):
                least = int(self.take("nat")) if self.sees("number") else None
                name = (least is None or self.take("<=")) and self.take("name")
                if least is not None or self.sees("<="):
                    yield name, ("bounds", *self.bounds(least))
                else:
                    yield name, ("once", self.expr() if self.skip("=") else ("name", "private"))
            elif part == "constraints" and self.skip("flag", "="):
                yield "flag", self.formula()
            else:
                yield (self.take("name"), self.take("="), self.expr())[::2]

    def model(self):
        name = self.take("model") and self.take("name")
        families = self.several(lambda: self.take("name"), "|") if self.skip("=") else None
        return name, families, [*self.items("union" if families else "model")] if not families or self.sees("{") else []

    def blocks(self):
        if self.skip("protocol"):
            return [("protocol", self.take("name") and None, [*self.items("protocol")])]
        models = [] if self.sees("constraints") or self.sees("prove") else [self.model()]
        while self.sees("model"):
            models.append(self.model())
        found = [("model", x[0], models) for x in models[-1:]]
        if self.skip("prove"):
            found.append(("prove", *(self.take("name"), self.take("."), self.take("name"))[::2]))
        while self.skip("constraints") and self.take("name"):
            found.append(("constraints", self.take("name") if self.skip("for") else None, [*self.items("constraints")]))
        return found


def parse(source):
    """For each block its keyword, the name of the model and the items, and by digest the names of files.
    All models are one block, each with its name, the families that it joins and its items."""
    found = (p := Parser(source)).blocks()
    return p.take("end") and (found, p.files)


# The canonical form


def shown(x):
    match x:
        case list():
            return shown(("list", x))
        case "node", name, _:
            args = ", ".join(shown(y) if name in FORMATS else key if y is True else f"{key} = {shown(y)}" for key, y in set_fields(x))
            return name.replace("automaton", "private") + f"({args})" * bool(args)
        case "list", inner:
            return f"[{', '.join(map(shown, inner))}]"
        case "or", inner:
            return " | ".join(map(shown, inner))
        case "times", name, y:
            return f"{name} * [{shown(y)}]"
        case "real", m, e:
            return f"{m}e{e}"
        case "text", s:
            return '"' + re.sub(r'(["\\])', r"\\\1", s) + '"'
        case "upto", least, most, step:
            return "private" + f" {least}" * (least != step) + f" <= {most}" + f" step {step}" * (step > 1)
        case word, y:
            return dict(file="file(0x{})", var="{}", by_layer="by_layer({})", tap="layer[{}].input")[word].format(shown(y))
    return str(x)


def formula(x):
    if type(x) is str:
        return x
    return f"(not {formula(x[1])})" if x[0] == "not" else f"({formula(x[1])} {x[0]} {formula(x[2])})"


def braced(head, lines):
    return f"{head} {{\n" + "".join(f"  {line}\n" for line in lines) + "}\n"


def blocks_of(layers):
    """The distinct ones, by first use."""
    return [*dict.fromkeys(x for x in parts(layers, BLOCKS) if kind(x) == "node")]


def model_lines(m, family):
    for v in sorted([*m.bounds, *m.once], key=lambda v: int(v[1:])):
        if v in m.bounds:
            yield "private {} <= {v} <= {}".format(*m.bounds[v], v=v) + f" step {m.bounds[v][2]}" * (m.bounds[v][2] > 1)
        else:
            yield f"private {v}" + f" = {shown(m.once[v])}" * (m.once[v] != "private")
    *own, (_, layers) = m.fields[2]
    given, varied = dict(set_fields(m.fields)), dict(*m.variants[:1])
    yield from (f"{key} = {shown(x)}" for key, x in own if key in given.keys() - varied or key == "used_tokens" and (family or m.bounds or m.once))
    names = {x: f"b{i}" for i, x in enumerate(blocks_of(layers), 1)}
    yield from (f"{name} = {shown(x)}" for x, name in names.items())
    yield f"layers = {shown(mapped(lambda x: names.get(x, x), layers, BLOCKS))}"
    yield from (f"require {shown(x)}" for x in m.requires)
    for i, x in enumerate(m.variants, 1):
        yield from braced(f"variant V{i}", (f"{key} = {shown(y)}" for key, y in x)).splitlines()


def models_text(s):
    names = [f"M{i + 1}" for i in range(len(s.families))] if s.union else ["M"]
    text = "".join(braced(f"model {name}", model_lines(m, s.union)) for name, m in zip(names, s.families))
    head = f"model M = {' | '.join(names)}"
    return text + (braced(head, (f"require {shown(x)}" for x in s.requires)) if s.requires else f"{head}\n" * s.union)


def prove_text(number):
    return f"prove M.V{number}\n"


def block_text(g):
    lines = [f"start_token = {g.start_token}"] * (g.start_token != "any")
    lines += [f"tokenizer = {shown(g.tokenizer)}"] * (g.tokenizer != "none")
    lines += (f"{name} = {shown(x)}" for name, x in g.items.items())
    lines += [f"flag = {formula(g.flag)}"] if g.flag else []
    return braced("constraints C", lines + [f"reveal = [{', '.join(g.reveal)}]"])


def protocol_text(par):
    return braced("protocol P", (f"{key} = {shown(x)}" for key, x in set_fields(par)))
