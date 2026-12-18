# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The block of constraints (spec/CONSTRAINTS.md)."""

from collections import namedtuple
from itertools import count

from statement.values import Error, Names, distinct, get, kind, mapped, parts, small, typed

Block = namedtuple("Block", "tokenizer items flag reveal start_token")
ITEMS = "Probe", "Question", "Classifier", "Regex", "Saturation", "Zero", "Piece", "Judge", "Scored"
LEVELS = dict(sum_levels=(0, 4, 8, 16, 32, 64, "any"), outlier_levels=(0, 1, "any"))


def named(formula):
    return [formula] if type(formula) is str else [y for x in formula[1:] for y in named(x)]


def of_kind(blocks, *names):
    """By name, such items of a block, or of a Spec's blocks."""
    return {name: x for g in ([blocks] if type(blocks) is Block else blocks) for name, x in g.items.items() if x[1] in names}


def served(g):
    """What batches prove: all but judges, and a flag that reads one."""
    away = of_kind(g, "Judge").keys()
    flag = g.flag if g.flag and not away & {*named(g.flag)} else None
    kept = lambda names: [x for x in names if x not in away and (flag or x != "flag")]
    return g._replace(items={x: g.items[x] for x in kept(g.items)}, flag=flag, reveal=tuple(kept(g.reveal)))


def of_judge(g, name):
    """The block of a judge's own key."""
    return Block("none", {name: g.items[name]}, None, (name,), get(g.items[name], "start_token"))


def probe(x, call):
    """The pool's own fields go to the probe, and a mean is compared as a mean."""
    if x[1] != "Probe":
        return x
    own, written = dict(x[2]), dict(call[2])
    if kind(pool := own["pool"]) == "node":
        if written.keys() & dict(pool[2]).keys():
            raise Error("Probe: beside any_token(..), window and min_hits stand in it")
        own |= dict(pool[2]) | {"pool": pool[1]}
    if (own["pool"], own["compare"]) == ("mean", "sum_at_least"):
        if "compare" in written:
            raise Error("Probe: a mean takes compare = mean_at_least or mean_at_most")
        own["compare"] = "mean_at_least"
    return *x[:2], tuple(own.items())


def numbered(items):
    """A private expression without id takes the least number that is free."""
    used = {get(y, "id") for x in items.values() for y in parts(x) if kind(y) == "node" and y[1] == "automaton"}
    free = (i for i in count() if i not in used)
    fill = lambda y: (*y[:2], (("id", next(free)), y[2][1])) if kind(y) == "node" and y[2][:1] == (("id", "none"),) else y
    return {name: mapped(fill, x) for name, x in items.items()}


def listed(blocks):
    """The allowed scores, a bit for each of the 42, and the greatest temperature."""
    if not (rule := next(iter(of_kind(blocks, "Scored").values()), None)):
        return [1 << 20, 0]
    sums, far = ({x.index(y) for y in get(rule, key)[1]} for key, x in LEVELS.items())
    return [sum(1 << a + 7 * b + 21 * e for a in sums for b in far for e in (0, 1)), get(rule, "max_temperature")]


def read(given, loose):
    items, fields, words = {}, {}, Names("constraints", loose)
    for name, x in given:
        if name in items or name in fields or name in words.language.words or not name[0].islower():
            raise Error(f"{name} is a word of the language, is bound twice or starts with a capital")
        if name in ("start_token", "tokenizer", "flag", "reveal"):
            fields[name] = x, [*items]
        else:
            items[name] = probe(typed(call := small(x, words), ITEMS, name, words), call)
    flag, above = fields.get("flag", (None, ()))
    if unknown := [y for y in (named(flag) if flag else ()) if y not in above or items[y][1] == "Scored"]:
        raise Error(f"flag: {unknown[0]} is no bit that stands above")
    field = lambda key, word, other: typed(small(fields.get(key, [("name", word)])[0], words), [word + ".", other], key, words)
    start, tokenizer = field("start_token", "any", "nat"), field("tokenizer", "none", "file")
    words.update((name, name) for name in [*items, *["flag"] * bool(flag)])
    if kind(reveal := small(fields.get("reveal", [None])[0], words)) != "list" or any(x not in words for x in reveal[1]):
        raise Error("reveal takes a list of the block's names")
    return Block(tokenizer, numbered(items), flag, distinct(reveal, "reveal")[1], start)


def sound(g):
    """What the prover wants of its form, each with the words for its failure."""
    behind = of_kind(g, "Classifier") or any(get(x, "pool") == "after_question" for x in of_kind(g, "Probe").values())
    yield not behind or of_kind(g, "Question"), "Classifier and pool = after_question aren't offered without Question"
    yield of_kind(g, "Scored", "Piece", "Judge").keys() <= {*g.reveal}, "Scored, Piece and Judge are revealed"
    yield served(g).flag == g.flag or {"flag", *named(g.flag)} <= {*g.reveal}, "a flag that reads a Judge is revealed, with all its bits"
    public = {x: kind(get(x, "pattern")) == "text" for x in of_kind(g, "Regex").values()}
    yield any(public.values()) == (g.tokenizer != "none"), "tokenizer, the file of the tokens' bytes, is set just if the block has a public Regex"
    yield all(y or get(get(x, "pattern"), "id") < 2 for x, y in public.items()), "Regex: the ids 0 and 1 are offered"
    yield all(y or get(x, "control") == "skipped" for x, y in public.items()), "Regex.control isn't offered beside a private pattern"
