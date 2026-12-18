# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""From a model's text and a frame to further words and constraints of the commit program (spec/COMPILER.md).

    python3 -m statement.narrow CLASS MODEL [SETTINGS]     prints them, a line each
"""

import json
import sys
from collections import defaultdict
from decimal import Decimal
from functools import cache
from math import prod

import numpy as np

from functions.ints.settings import GATE_SCALES
from statement import spec, turns
from statement.syntax import shown
from statement.values import Error, changed, get, inner, kind, mapped, parts
from statement.views import HEATS, SCHEMES, families, items, viewed, views

TOP, WHOLE = "model/spec", "model/"
OPEN = "count", "cases", "free", "stack", "once"
FILES = {}  # by digest
DEAR, WIDER = range(66, 97, 6), 384  # groups of neurons; a step of public sizes alone


class Refused(Exception):
    def __init__(self, where, s, v, why=""):
        self.where, self.s, self.v, self.why = where, s, v, why


@cache
def is_closed(v):
    return kind(v) not in OPEN and all(map(is_closed, inner(v)))


@cache
def is_public(s):
    return not any(x == "private" or kind(x) in ("or", "times", "var", "upto") for x in parts(s))


def numbers(x):
    """Of a literal, a file, or the entry of a file."""
    match x:
        case "list", own:
            return [*map(numbers, own)]
        case "file", digest, *entry:
            return FILES[digest][entry[0]] if entry else FILES[digest]
    return x


@cache
def at_layer(x, i):
    def entry(y):
        if kind(y) != "by_layer":
            return y
        if i >= len(own := y[1][1] if y[1][0] == "list" else numbers(y[1])):
            return "none"
        return (*y[1], i) if type(own[i]) is list else own[i]

    return mapped(entry, x)


@cache
def turned(s):
    """A RoPE with the words that theta and one amplitude give."""
    from functions.menu.angles import SPAN, TURN

    def whole(a):
        if kind(a) == "or":
            return "or", tuple(map(whole, a[1]))
        if kind(a) in ("list", "file") and len(own := numbers(a)) == 64 and {*map(str, own)} == {str(own[0])} and own[0] % 2**SPAN == 0:
            return own[0]
        return a << SPAN if type(a) is int else a

    s = changed(s, amplitude=whole(get(s, "amplitude")))
    if dict(s[2]).get("theta", "none") == "none":
        return s
    real = lambda x: x if type(x) is int else Decimal(x[1]).scaleb(x[2])
    own = get(s, "scaling")
    scaling = {"kind": own[1]} | dict(zip(turns.KEYS[own[1]].split(), map(real, inner(own)))) if own != "none" else {}
    z = turns.turned_by(tuple(turns.frequencies({"base": real(get(s, "theta")), "scaling": scaling})), 32)[1]
    return changed(s, theta="none", scaling="none", rotation=items(turns.whole(z << TURN).tolist()))


def enter(g, bit):
    """A switch implies those above it."""
    return *(x for x in g if x.startswith(TOP) or x.endswith(("/state_space", "/through")) or not bit.startswith("mask/")), bit


# Public values at free places. Each function gives lines, or raises.


def within(s, word):
    if word.place.endswith("times"):  # The word says how often the scale goes into the largest.
        if s not in range(1, GATE_SCALES + 1) or GATE_SCALES % s:
            raise Error(f"divisors of {GATE_SCALES}")
        return GATE_SCALES // s - 1
    if type(s) is not int or not word.range[0] <= s <= word.range[1]:
        raise Error("from {} to {}".format(*word.range))
    return s


def tokens(s, word, g, _):
    return [("lever", "tokens", word, g, (word.range[1] if s == "all" else within(s, word),))]


def hot(s, word, g, _):
    return [("off", (*g, f"!{x}@{within(s, word)}")) for x in ("mask/d0", word.place)]


def window(s, word, g, _):
    """By distance the word is 0, and then its unit."""
    loses = lambda n, x: ("same", g, (1, f"{word.place}@{n}"), (x,))
    if s == "causal":
        return [loses(word.range[1], 0)]
    a, b, step = n[1:] if kind(n := get(s, "length")) == "upto" else (n, n, 1)
    if step > 1 or type(a) is not int:
        raise Error("a number, or private in place with the step 1")
    return [loses(a - 1, 0)] * (within(a, word) > word.range[0]) + [loses(within(b, word), word.unit)]


def pin(s, word, g, owner):
    first = [("off", (*g, f"!{x}@0")) for x in word.masks if x in ("mask/wide_group", "mask/wide_expert")]
    return [*first, ("lever", "pin", word, g, pinned(s, word, owner if word.masks[1:] else None))]


@cache
def pinned(s, word, owner):
    """The ones of each mask, or 1 without masks, and the entries. An integer for all entries has zeros ahead."""
    how, by = word.split or (None, None)
    if type(s) is int and how != "spare":
        return *[0] * max(len(word.masks), 1), within(s, word)
    if word.row is None or type(own := numbers(s)) is str:
        raise Error("an integer" + " or an array" * (word.row is not None))
    x = np.array(own, object) if type(own) is list else np.full((word.unit, *word.row), own, object)
    n, rest = divmod(len(x), word.unit)
    if rest or not n or x.shape[1:] != tuple(y or len(x) for y in word.row) or n > 1 and not word.masks:
        raise Error("an array of the field's shape")
    ones = [n]
    if word.masks[1:]:
        k = next(p for p in range(1, n + 1) if n % p == 0 and n // p <= by) if how == "parts" else get(owner, by)
        if type(k) is not int or how == "inner" and k % word.unit or n % (k := k // word.unit if how == "inner" else k):
            raise Error("an array wants public sizes")
        ones = [n // k, k] if how == "inner" else [k, n // k]
    return *ones, *(within(y, word) for y in x.flat), *[0] * (x[0].size * by if how == "spare" else 0)


LEVERS = dict(tokens=tokens, hot=hot, window=window, pin=pin)


class Narrow:
    """For family j. Its results are lists of lines, as tuples, of choices (choice, gate, [(pick, lines)]), and of marks that settled() takes out."""

    def __init__(self, settings, j, family):
        self.settings, self.j, self.family = settings, j, family
        self.tables = [name for name, x in family.once.items() if spec.nodes(x, "RoPE")]

    def whole(self, v, g, s=None):
        return self.run(s or self.family.fields, v, g, f"{TOP}/f{self.j}", (), None)

    def run(self, s, v, g, path, where, owner):
        """'where' is the place in the text, for messages, and 'owner' the constructor that has the field."""
        if s == (v[1] if kind(v) == "free" else v) or kind(s) == "file" and is_closed(v) and items(numbers(s)) == v:
            return []
        if kind(v) == "cases":
            tried = [self.tried(s, x, enter(g, h), f"{path}/c{j}", where, owner) for j, (h, x) in enumerate(v[1])]
            self.some(tried)
            return [y for (h, _), x in zip(v[1], tried) for y in ([("off", enter(g, h))] if isinstance(x, Refused) else x)]
        if kind(s) == "or":
            return self.choice(s, v, g, path, where, owner)
        if kind(v) in OPEN:
            return getattr(self, v[0])(s, v, g, path, where, owner)
        if kind(s) == kind(v) == "node" and s[1] == v[1]:
            if s[1] == "RoPE":
                s = self.told(turned, s, where, v)
            if s[1] == "TiledMLP" and not spec.span(self.family, get(s, "top_k"))[0]:
                self.unread(s, v, where)
            pairs = [(x, y, k, (*where, (s[1], k)), s) for (k, x), (_, y) in zip(s[2], v[2], strict=True)]
        elif kind(s) == kind(v) == "list" and len(s[1]) == len(v[1]) and not is_closed(v):
            pairs = [(x, y, i, (*where, i), owner) for i, (x, y) in enumerate(zip(s[1], v[1]))]
        else:
            raise Refused(where, s, v)
        return [line for x, y, step, *more in pairs for line in self.run(x, y, g, f"{path}/{step}", *more)]

    def unread(self, s, v, where):
        for key in "expert_gate_scale", "expert_act", "expert_tile_scale", "router":
            if Narrow(self.settings, self.j, self.family).run(get(s, key), get(v, key), (), "", own := (*where, (s[1], key)), s):
                raise Refused(own, get(s, key), "private", "beside a top_k that may be 0")

    def told(self, f, s, where, v, *more):
        try:
            return f(s, *more)
        except (Error, AssertionError) as why:
            raise Refused(where, s, v, str(why))

    def tried(self, *given):
        try:
            return self.run(*given)
        except Refused as why:
            return why

    def some(self, tried):
        if all(isinstance(x, Refused) for x in tried):
            raise max(tried, key=lambda x: len(x.where))

    def choice(self, s, v, g, path, where, owner):
        tried = [self.tried(x, v, (f"{path}/p{j}",), f"{path}/a{j}", (*where, f"|{j}"), owner) for j, x in enumerate(s[1])]
        self.some(tried)
        left = [j for j, x in enumerate(tried) if not isinstance(x, Refused)]
        if not left[1:]:
            return self.run(s[1][left[0]], v, g, f"{path}/a{left[0]}", (*where, f"|{left[0]}"), owner)
        return [("choice", g, [(f"{path}/p{j}", tried[j]) for j in left])]

    def once(self, s, v, g, path, where, owner):
        """Tables of angles take the frame's in their order."""
        if kind(s) != "var":
            if not is_public(s):
                raise Refused(where, s, v, "a model has one value here: a variable, or a public one")
            return self.run(s, v[2], g, path, where, owner)
        if s[1] not in self.family.once or v[1][-1].isdigit() and self.tables[int(v[1][-1]) :][:1] != [s[1]]:
            raise Refused(where, s, v)
        return [("home", v[1], s[1], where), *self.run(self.family.once[s[1]], v[2], g, path, where, owner)]

    def count(self, s, v, g, path, where, _):
        _, unit, masks, most, least = v
        if kind(s) == "var" and s[1] in self.family.once and unit != WIDER and not any(x.startswith("mask/layer") for x in masks):
            return self.once(s, ("once", f"{masks}", v), g, path, where, _)
        match s:
            case int():
                name, low, high, step = None, s, s, s
            case "upto", low, high, step:
                name = path + "/n"
            case "var", x if x in self.family.bounds:
                name, low, high, step = f"{TOP}/var/f{self.j}/{x}", *self.family.bounds[x]
            case _:
                raise Refused(where, s, v)
        if low < least or high > most or step % unit or name and unit == WIDER:
            raise Refused(where, s, v)
        return [("size", g, v, name, low, high, step)]

    def free(self, s, v, g, path, where, owner):
        if kind(s) == "var":
            raise Refused(where, s, v, "the frame has a value for each place")
        if "require" in self.settings and v[3].masks[1:] and v[3].split[0] == "parts" and type(s) is not int and len(numbers(s)) in DEAR:
            raise Refused(where, s, v, "beside require lines, since three parts would cost less than two")
        return self.told(LEVERS[v[2]], s, where, v, v[3], g, owner)

    def stack(self, s, v, g, path, where, _):
        places, alike = v[1], s[0] == "times"
        least, n, step = self.family.bounds[s[1]] if alike else (len(s[1]), len(s[1]), 1)
        if not 0 < least <= n <= len(places) or step > 1:
            raise Refused(where, s, v)
        found = [("off", (*g, "!" + places[least - 1][0]))] * (least > 1) + [("off", enter(g, x)) for x, _ in places[n : n + 1]]
        for i, (live, x) in enumerate(places[:n]):
            own = at_layer(s[2] if alike else s[1][i], i)
            found += self.run(own, x, enter(g, live) if alike else g, f"{path}/{i}", (*where, i), None)
        return found


class Able(Narrow):
    """It only tells whether there is a match."""

    @cache
    def known(self, s, v, owner):
        try:
            return super().run(s, v, (), "", (), owner)[:0]
        except Refused as why:
            return why

    def run(self, s, v, g, path, where, owner):
        if isinstance(found := self.known(s, v, owner if kind(v) == "free" else None), Refused):
            raise Refused((*where, *found.where), found.s, found.v, found.why)
        return found


def every(found):
    for x in found:
        yield from (y for _, own in x[2] for y in every(own)) if x[0] == "choice" else [x]


def settled(found):
    """With lines for sizes. A word whose places all read one size in the frame's steps is left out, if masks can hold its bounds."""
    places, homes = defaultdict(set), {}
    for x in every(found):
        if x[0] == "home" and (homes.setdefault(x[1], x[2]), homes.setdefault(x[2], x[1])) != (x[2], x[1]):
            raise Error(f"{place_of(x[3])}: a model has one value here, and so one variable")
        if x[0] == "size":
            places[x[3]].add(x[2])

    def lines(x):
        match x:
            case "choice", g, picks:
                return [("choice", g, [(pick, walk(own)) for pick, own in picks])]
            case "size", g, (_, unit, masks, most, least), str(name), low, high, step if step == unit and len(places[name]) == 1 and (
                not masks[1:] or low == least
            ):
                bit = masks[0].rstrip("+")
                above = ("most", g, high, (unit, *masks)) if masks[1:] else ("off", (*g, f"{bit}@{high // unit}"))
                return [above] * (high < most) + [("off", (*g, f"!{bit}@{low // unit - 1}"))] * (low > least)
            case "size", g, (_, unit, masks, *_), name, low, high, step:
                word = [("word", name, low // step, high // step)] if name else []
                return [*word, ("same", g, (unit, *masks), (step, *[name] * bool(name)))]
        return [x] * (x[0] != "home")

    walk = lambda own: [y for x in own for y in lines(x)]
    return walk(found)


def flat(found):
    for x in found:
        if x[0] == "choice":
            yield from (("word", pick, 0, 1) for pick, _ in x[2])
            yield "one", x[1], *(pick for pick, _ in x[2])
            yield from (line for _, own in x[2] for line in flat(own))
        else:
            yield x


def printed(line):
    def token(x):
        if type(x) is not tuple:
            return str(x)
        return "*".join(map(str, x)) if x[:1] and type(x[0]) is int else f"[{' '.join(x)}]"

    if line[0] == "lever":
        return f"lever {line[1]} {line[2].place} {token(line[3])} {','.join(map(str, line[4]))}"
    return " ".join(map(token, line))


# Messages


def place_of(where):
    i = next((x for before, x in zip(where, where[1:]) if type(x) is int and ("model", "layers") in where), None)
    return ".".join([x for x in where if type(x) is tuple][-1]).removeprefix("model.") + f" in layer {i}" * (i is not None)


def said(x):
    match x:
        case "count", unit, _, most, least:
            return f"{least} to {most}" + f" in steps of {unit}" * (unit > 1)
        case "cases", pairs:
            return ", ".join(dict.fromkeys(said(y) for _, y in pairs))
        case "once", _, y:
            return said(y)
        case "free", idle, *_:
            return f"{shown(idle)}, or a public value"
        case "stack", places:
            return f"1 to {len(places)} layers"
        case "list", own if not is_closed(x) or any(kind(y) != "int" for y in own):
            return f"{len(own)} items" if own[3:] else f"[{', '.join(map(said, own))}]"
        case "node", name, fields if not is_closed(x) or fields[4:]:
            return name + "(..)"
        case "times", name, _:
            return name + " * [..]"
        case "file", *_:
            return "file(..)"
    return dict(True_="set", False_="unset").get(f"{x}_") or shown(x)[:80]


def reason(why, j=None):
    return f"family {j}, " * bool(j) + f"{place_of(why.where)} = {said(why.s)} isn't offered{f' ({why.why})' * bool(why.why)}; offered: {said(why.v)}"


# The whole


@cache
def matched(key):
    s, found = spec.read((c := json.loads(key))["pattern"]), []
    scheme = lambda m: get(m.fields, "numerics")
    if lost := {*map(scheme, s.families)} - {SCHEMES[x] for x in viewed(c)}:
        raise Error(f"numerics = {min(lost)} isn't offered in this frame")
    for k, (name, v) in enumerate(views(c).items()):
        g, own = (f"mask/start/{name}/family",), [Narrow(c, j, m) for j, m in enumerate(s.families, 1) if scheme(m) == SCHEMES.get(name)]
        picks = [f"{TOP}/c{k}/p{x.j}" for x in own]
        for x, pick in zip(own, picks):
            try:
                x.found = settled(x.whole(v, (pick,) if own[1:] else g))
                for able in (Able(c, x.j, y) for y in (x.family, *valued(x.family))):
                    [able.whole(v, g, y) for y in decided(x.family.fields)]
                    able.whole(v, g)
            except Refused as why:
                raise Error(reason(why, s.union and x.j))
        found += [("choice", g, [(pick, x.found) for x, pick in zip(own, picks)])] if own[1:] else own[0].found if own else [("off", g)]
    return found


def decided(p):
    """The value with one choice made, in all ways. Of equal items in a list the first stands for all."""
    at = lambda own, i, x: (*own[:i], x, *own[i + 1 :])
    match p:
        case "or", own:
            return [y for x in own for y in (x, *decided(x))]
        case "node", name, own:
            return [("node", name, at(own, i, (key, y))) for i, (key, x) in enumerate(own) for y in decided(x)]
        case "list", own:
            return [("list", at(own, own.index(x), y)) for x in dict.fromkeys(own) for y in decided(x)]
        case "times", name, x:
            return [("times", name, y) for y in decided(x)]
    return []


def valued(m):
    return [m._replace(once=m.once | {name: y}) for name, x in m.once.items() for y in decided(x)]


def compiled(settings):
    """The tree of lines."""
    FILES.update(settings.get("files", {}))
    return matched(json.dumps({key: x for key, x in settings.items() if key != "files"}, sort_keys=True))


def lines(settings):
    return [*dict.fromkeys(flat(compiled(settings)))] if "pattern" in settings else []


def is_loose(settings):
    """Whether all lines are upper bounds on sizes."""
    return all(x[0] == "most" or x[0] == "off" and x[1][-1].startswith("mask/") and "@" in x[1][-1] for x in lines(settings))


# Members


class Misfit(Exception):
    pass


def words(settings, value, holds):
    """A member's words. value(name) is the sum of a run of the frame's words, and holds(lever, word, numbers) tests a lever."""

    def product(x, known):
        return prod(y if type(y) is int else known[y] if y.startswith(TOP) else value(y) for y in x)

    def active(g, known):
        bit = lambda x: known.get(x, 0) if x.startswith(TOP) else value(x)
        return all(1 - bit(x[1:]) if x[0] == "!" else bit(x) for x in g)

    def step(x, known):
        match x:
            case "choice", g, picks if active(g, known):
                found, why = {}, None
                for pick, own in picks:
                    try:
                        for k in walk(own, [known | {pick: 1}]):
                            found.setdefault(tuple(y for y in k.items() if "/var/" in y[0]), k)
                    except Misfit as e:
                        why = why or e
                if not found:
                    raise why
                return [*found.values()]
            case "off", g if active(g, known):
                raise Misfit(f"the spec doesn't admit {' '.join(g).replace('mask/', '')}")
            case "same", g, a, b if active(g, known):
                if not (found := factored(product(a, known), b, known, limits)):
                    raise Misfit(f"{g[-1].removeprefix('mask/')}: the spec doesn't admit {printed(('', a))[1:]} = {product(a, known)}")
                return found
            case "most", g, most, a if active(g, known) and product(a, known) > most:
                raise Misfit(f"{g[-1].removeprefix('mask/')}: the spec admits {printed(('', a))[1:]} up to {most}")
            case "lever", name, word, g, own if active(g, known) and not holds(name, word, own):
                raise Misfit(f"{word.place}: the model doesn't have the spec's value")
        return [known]

    def walk(found, left):
        for x in found:
            tried, why = [], None
            for known in left:
                try:
                    tried += step(x, known)
                except Misfit as e:
                    why = why or e
            if not tried:
                raise why
            left = tried
        return left

    limits = {x[1]: x[2:] for x in lines(settings) if x[0] == "word"}
    return {name: low for name, (low, _) in limits.items()} | walk(compiled(settings), [{}])[0]


def factored(n, b, known, limits):
    """The words with which the product b is n."""
    k, *name = b
    if name and n % k == 0 and limits[name[0]][0] <= n // k <= limits[name[0]][1]:
        known = {name[0]: n // k} | known
    return [known] * (n == k * prod(known.get(x, -1) for x in name))


if __name__ == "__main__":
    from functions.menu import classes
    from statement import derive, narrow, specified

    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    try:
        s = specified.load(sys.argv[2])
        c = classes.listed(sys.argv[1]) | json.loads(sys.argv[3] if sys.argv[3:] else "{}") | derive.narrowing(s)
        print(*map(narrow.printed, narrow.lines(c)), sep="\n")
    except Error as why:
        sys.exit(f"refused: {why}")
