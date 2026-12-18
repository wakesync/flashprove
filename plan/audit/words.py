# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tries false words on a class's one-time program (spec/HIDING.md, section 6). Each keeps all tests but one. It shares no code with the planner."""

import json
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, pairwise

import numpy as np

from plan.audit.common import PRIME, SMALL, kept


def small(c):
    """A constant such as -3 or 1 / 2^k."""
    k, x = min(
        ((k, (int(c) * 2**k + 2**64) % PRIME - 2**64) for k in range(40)), key=lambda pair: abs(pair[1]) >= 2**64
    )
    return x * pow(2, -k, SMALL) % SMALL


class Tests:
    """The terms that read nothing but words and coins, modulo a small prime."""

    def __init__(self, lines, words):
        self.words, self.sizes, self.made, self.coins = words, {}, defaultdict(list), {}
        for x in lines:
            self.sizes[x.get("name")] = x.get("n")
            if out := x.get("out"):
                self.made[out if isinstance(out, str) else out["b"]].append(x)
        self.terms = [x for x in lines if x["op"] == "sum" and x["out"]["b"].startswith("phi.")]
        self.readers = defaultdict(dict)  # of the words that begin at each place
        for i, x in enumerate(self.terms):
            for first in self.inputs(x):
                self.readers[first][i] = x

    @kept
    def sources(self, name):
        return set().union(*({x["first"]} if x["op"] == "words" else self.inputs(x, name) for x in self.made[name]))

    def inputs(self, x, own=None):
        views = x["in"] if x["op"] == "sum" else [x["in"]] if x["op"] == "copy" else []
        return set().union(*(self.sources(v["b"]) for v in views if v["b"] != own))

    def coins_in(self, x, own=None):
        views = x["in"] if x["op"] == "sum" else []
        return set().union(
            *(
                {(v["b"], v.get("o", 0))} if v["b"].startswith("coins.") and not any(v["s"]) else self.under(v["b"])
                for v in views
                if v["b"] != own
            )
        )

    @kept
    def under(self, name):
        return set().union(*(self.coins_in(x, name) for x in self.made[name]))

    def lost(self, facts, masks):
        """Those facts on words alone that have no coin of their own, on just the words that they read. Numbers may come with their axes' masks."""
        found = defaultdict(set)
        for x in (x for x in self.terms if x["tag"] in ("words", "words/spec") or x["tag"] == "words/bits" and len(self.inputs(x)) > 1):
            for coin in self.coins_in(x):
                found[coin] |= self.inputs(x)
        wanted, found = Counter(frozenset().union(*map(self.sources, names)) for names in facts), Counter(
            map(frozenset, found.values())
        )
        spare = found - wanted
        for fact in (wanted - found).elements():
            spare[x := next((x for x in +spare if fact - masks and fact < x <= fact | masks), None)] -= 1
            yield from [fact] * (not x)

    def total(self, terms, words):
        def at(view, dims):
            return (
                view.get("o", 0)
                + sum(s * i for s, i in zip(view["s"], np.indices(dims, sparse=True)))
                + np.zeros(dims, int)
            )

        def term(x):
            views = x["in"] if x["op"] == "sum" else [x["in"]]
            return reduce(
                lambda a, v: a * value(v["b"])[at(v, x["dims"])] % SMALL,
                views,
                np.full(x["dims"], small(x.get("scale", 1))),
            )

        @cache
        def value(name):
            out = np.zeros(self.sizes[name], int)
            for x in self.made[name]:
                if x["op"] in ("sum", "copy"):
                    out[at(x["out"], x["dims"])] *= x.get("add", False)
                    np.add.at(out, at(x["out"], x["dims"]), term(x))
                elif x["op"] == "eq":
                    r = value(x["r"]["b"])[x["r"].get("o", 0) :][: (x["n"] - 1).bit_length()]
                    out = reduce(lambda a, y: np.concatenate([a * (1 - y) % SMALL, a * y % SMALL]), r, np.ones(1, int))[
                        : x["n"]
                    ]
                elif x["op"] == "coins":
                    out = self.coins.setdefault(name, np.random.default_rng().integers(SMALL, size=out.size))
                elif x["op"] != "zero":
                    out = words[x["first"] :][: x["n"]] if x["op"] == "words" else np.array([*map(small, x["data"])])
                out = out % SMALL
            return out

        total, words = sum(int(term(x).sum()) for x in terms) % SMALL, None
        value.cache_clear()
        return total

    def passed(self, runs, changes):
        """Those changes of these runs of words that leave the total of the sums over them as it is."""
        terms = {
            i: x
            for first, *_ in runs
            for i, x in self.readers[first].items()
            if x["tag"] == "words/bits" or x["tag"] == "words" and x["dims"] != [1]
        }.values()
        honest, kept = self.total(terms, self.words), [
            (first, self.words[first : first + n].copy()) for first, n, *_ in runs
        ]
        for fault, change in changes.items():
            change(self.words)
            total = self.total(terms, self.words)
            for first, words in kept:
                self.words[first : first + words.size] = words
            if total == honest:
                yield fault


def false_labels(hot, number, count):
    """Changes of the first two tiles, which must be one tensor's, and of the last, which they treat as blank."""

    def changed(step):
        return lambda words: step(*(words[first : first + n].reshape(-1, count) for first, n, _ in (hot, number)))

    def twice(hot, number):
        number[:, -1], hot[:, -1] = number[:, 0], hot[:, 0]

    def mixed(hot, number):
        """Two tensors share their first tiles, if any have numbers of one length."""
        pairs = [(a, b) for a, b in combinations(hot[hot.any(1)].argmax(1), 2) if (number[:, a] == number[:, b]).all()]
        for a, b in pairs[:1]:
            hot[:, a], hot[:, b] = 2 * hot[:, a] - hot[:, b], 2 * hot[:, b] - hot[:, a]
        hot[:, 0] *= 1 + (not pairs)

    def halves(hot, number):
        number[:2, :2] = pow(2, -1, SMALL)

    def wide(hot, number):
        number[:2, 0], number[:, 1], hot[:, 1] = 1, 1, 0

    def both(hot, number):
        hot[:, 0] += np.roll(hot[:, 0], 1)

    return {
        "may repeat": changed(twice),
        "aren't bits": changed(mixed),
        "may have half bits": changed(halves),
        "may lack a bit": changed(wide),
        "may name two tensors": changed(both),
    }


def faults(path, unseen, facts=(), outside=False, refused=False):
    """Yields the faults, and adds the labels that this model leaves blank to 'unseen'. A sample may be outside the spec that narrows its class.
    That of a family which the class shuts out must be refused."""
    lines, names = [*map(json.loads, open(f"{path}.class"))][1:], json.load(open(f"{path}.names"))
    digits = np.fromfile(f"{path}.words", np.int8).reshape(8, -1).astype(int)
    tests = Tests(lines, sum(digits[d] << 8 * d for d in range(8)))
    fail = tests.total(
        [x for x in tests.terms if x["tag"].startswith("words") and not (outside and x["tag"] == "words/spec")],
        tests.words,
    )
    if bool(fail) != refused:
        yield "the words fail their own tests" if fail else "the words of a family that is off pass"
    yield from (
        f"nothing relates {[name for name, x in names.items() if x[0] in fact]}"
        for fact in tests.lost(facts, {x[0] for name, x in names.items() if name.startswith("mask/")})
    )
    firsts = {x["out"]["b"]: x["first"] for x in lines if x["op"] == "words"}
    steps = {
        firsts[x["in"][0]["b"]]: x["in"][0]["s"][0]
        for x in reversed(lines)
        if x["op"] == "sum" and len(x["in"]) == 1 and x["in"][0]["b"] in firsts
    }
    runs = sorted((first, n) for first, n, *_ in names.values())
    if any(a + n > b for (a, n), (b, _) in pairwise(runs)) or {
        (x["first"], x["n"]) for x in lines if x["op"] == "words" and not x["out"]["b"].startswith("words.")
    } != {*runs}:
        yield "runs of words overlap, or aren't those that are named"
    for name, (first, n, limits, *form) in names.items():
        tries, runs = {}, [names[name]]
        if name.endswith("/tensor") and not tests.words[first : first + n].any():
            unseen.add(("labels", name))
        elif name.endswith("/tensor"):
            count = steps[first]
            runs.append(names[name[:-6] + "number"])
            tries = false_labels(*runs, count if count > 1 else n)
        elif name.startswith("mask/") or limits and limits[1] - limits[0] < 2:
            tries = {"aren't bits": lambda words: words.put(first + n - 1, (limits or [0])[0] + 2)}
            tries |= (
                {"aren't a run": lambda words: words.put([first, first + 1], [0, 1])} if n > 1 and not limits else {}
            )
            tries |= (
                {"may be other bits": lambda words: words.put([first, first + 1], words[[first + 1, first]])}
                if name.startswith("pages")
                else {}
            )
        elif limits and sum(x["tag"].startswith("advice") for x in tests.readers[first].values()) < 2:
            yield f"{name} has no range"
        elif not (limits or name.endswith("/number")):
            yield f"nothing tests {name}"
        yield from (f"the words {name} {fault}" for fault in (tests.passed(runs, tries) if tries else ()))
