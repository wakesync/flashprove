# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The words and rules that a spec adds to a class's one-time program (spec/COMPILER.md)."""

import re
from contextlib import contextmanager
from functools import cache
from math import prod

import numpy as np

from functions.ints.known import Misfit
from functions.menu.rules import LIMB
from functions.super.format import WEIGHTS
from plan.rooms import Mask, Size, masks_of
from plan.tensors import Axis, Told, size
from statement import narrow

OWNERS = dict(wide="wide_out_", narrow="out_", attention="o_", state_space="step_scale|z_scale|floor")  # of small weights, by kind


def among_weights(place):
    return place.startswith("layer") and "/super/" in place


def entries(path):
    return sum(x << 8 * d for d, x in enumerate(np.fromfile(path, np.int8).reshape(WEIGHTS[path.name].digits, -1).astype(int)))


def small_weights(c, folder):
    """The entries of those that the spec may pin."""
    places = {x[2].place for x in narrow.lines(c) if x[0] == "lever" and among_weights(x[2].place)}
    return {x: entries(folder / x).tolist() for x in sorted(places) if (folder / x).exists()}


def parted(word, numbers):
    """The ones of each mask, or nothing, and the entries."""
    n = max(len(word.masks), 1)
    return dict(zip(word.masks, numbers)) if numbers[0] else None, np.array(numbers[n:], object)


def corner(axes, ones):
    return tuple(slice(next((ones[y] for m in masks_of(a.size) if (y := "mask/" + m.name) in ones), int(a.size))) for a in axes)


class Narrowed:
    def __init__(self, R, layers, strict=False):
        """Other models than members get the least words, unless it is strict."""
        self.R, self.layers, c = R, layers, R.settings
        self.lines = [x for x in narrow.lines(c) if x[0] in ("word", "one") or R.cut.isdisjoint(y[5:] for y in x[1 + 2 * (x[0] == "lever")])]  # Else the gate is 0.
        if self.lines and R.F.plan and not R.F.program.toy:
            R.once.pace()
        self.limits = {x[1]: x[2:] for x in self.lines if x[0] == "word"}
        try:
            self.words = narrow.words(c, self.value, self.holds) if self.lines else {}
        except narrow.Misfit as why:
            if strict:
                raise Misfit(f"it is no member of the spec: {why}")
            self.words = {name: low for name, (low, _) in self.limits.items()}

    @contextmanager
    def apart(self):
        """The identities that come meanwhile are the spec's."""
        n = len(found := getattr(self.R.once, "identities", []))
        yield
        if found[n:]:
            self.R.once.narrowing += found[n:]
            del found[n:]

    # The frame's words

    def runs(self, name):
        """One, or the low and the high part."""
        first, family, key = (*name.split("/"), None)[:3]
        if name not in self.R.words:
            m = next(m for m in (self.layers[int(first[5:])] if first.startswith("layer") else self.R.owners) if m.family == family)
            m.heats() if name == narrow.HEATS else m.told(key)
        words = self.R.words
        return [words[name + "/low"], words[name + "/high"]] if name + "/low" in words else [words[name]]

    def entry(self, name):
        """The run, and the place in it. far goes by distance."""
        name, _, n = name.partition("@")
        return name, n and ((int(n) // 32, 32 + int(n) % 32) if name.endswith("/far") else (int(n),))

    def value(self, name):
        name, at = self.entry(name)
        if name[5:] in self.R.cut:
            return 0
        if name.startswith("mask/"):
            n = Mask.made[name.rstrip("+")].live
            return int(at[0] < n) if at else max(n, name[-1] == "+")
        return int(np.sum(self.runs(name)[0].data[at or ()]))

    @cache
    def named(self, name):
        """The sum of a run of words, or an entry."""
        R = self.R
        if name[5:] in R.cut:
            return 0
        if name[0] == "!":
            return 1 - self.named(name[1:])
        if name[-1] == "+":
            return self.named(name[:-1]) + self.named(f"!{name[:-1]}@0")
        if name in self.limits:
            word = R.F.told(name, (), np.array(self.words[name], object), max(self.limits[name][1], 1))
            word.range = tuple(self.limits[name])
            return word
        name, at = self.entry(name)
        word = self.mask(name) if name.startswith("mask/") else self.runs(name)[0]
        if at and any(masks_of(a.size) for a in word.axes) and isinstance(word, Told):  # An entry is read without masks.
            word, old = Told(name, [Axis(f"all{int(a.size)}", int(a.size), kept=True) for a in word.axes], word.data, word.most), word
            word.range = old.range
        return word.at(dict(zip(word.axes, at))) if at else word.sum(word.axes)

    @cache
    def mask(self, name):
        m = Mask.made[name]
        return self.R.once.mask(Size(m.room, m.live, parts=((frozenset([m]), m.room, m.live),)), Axis(f"all{m.room}", m.room, kept=True))

    def product(self, x):
        return prod(y if type(y) is int else self.named(y) for y in x)

    def pinned(self, place, due):
        """Words, the entry of their first axis if only one counts, and what is due there."""
        if place == "model/ints/turn":
            return [(*self.runs("model/ints/within_" + x), 1, due[i % len(due) :: 2]) for i, x in enumerate(("cos", "sin"))]
        if place == "model/ints/amplitude":
            return [(*self.runs("model/ints/span_cos"), 0, due)]
        own = self.runs(place)
        return zip(own, [None] * 2, (due % 2**LIMB, due >> LIMB) if own[1:] else [due])

    def numbers(self, word):
        """The live entries of words."""
        live, unit = {x: self.value(x) for x in word.masks}, np.array([1, 2**LIMB], object)
        own = [x.data[*(corner(x.axes, live) if at is None else [at]), ...].ravel() for x, at, _ in self.pinned(word.place, unit)]
        return np.ravel(own, "F") if word.place.endswith("turn") else sum(x * y for x, y in zip(own, unit))

    # Levers

    def holds(self, name, word, numbers):
        """It tells alternatives apart."""
        if name == "tokens":
            return self.R.model["ends"]["used"] == numbers[0]
        ones, due = parted(word, numbers)
        if any(self.value(x) != n for x, n in (ones or {}).items()):
            return False
        return np.all(due == (self.R.model.get("small", {}).get(word.place, due) if among_weights(word.place) else self.numbers(word)))

    def pin(self, on, word, numbers, w):
        R, (ones, due) = self.R, parted(word, numbers)
        if among_weights(word.place) and (key := word.place.rsplit("/", 1))[1] not in w:  # No member picks this.
            assert f"{key[0]}/{next((x for x, y in OWNERS.items() if re.match(y, key[1])), 'experts')}" in R.cut, word.place
            return
        for mask, n in (ones or {}).items():
            R.once.holds(on * (self.named(mask) - n))
        for x, at, y in [(w[word.place.rsplit("/", 1)[1]], None, due)] if among_weights(word.place) else self.pinned(word.place, due):
            x = x if at is None else x.at({x.axes[0]: at})
            if ones is not None:
                table = np.zeros([int(a.size) for a in x.axes], object)
                table[at] = y.reshape(table[at := corner(x.axes, ones)].shape)
            R.once.holds(on * (x - (y[0] if ones is None else R.F.public(x.axes, table))))

    def tokens(self, on, word, numbers, _):
        """Just the tokens from n on are unused. A token's number is cut into its last three digits and the others."""
        unused, F = self.ends.head["unused"], self.R.F
        high, low = unused.axes[:-3], unused.axes[-3:]
        (a, b), x, y = divmod(numbers[0], size(low)), np.arange(size(high)), np.arange(size(low))
        F.rule(on * (unused - F.public(high, 1 * (x > a)) - F.public(high, 1 * (x == a)) * F.public(low, 1 * (y >= b))))

    def levers(self, start, w={}):
        for _, name, word, gate, numbers in (x for x in self.lines if x[0] == "lever" and x[2].place.startswith(start)):
            with self.apart():
                getattr(self, name)(self.product(gate), word, numbers, w.get("super"))

    def model(self, ends):
        self.ends = ends
        self.levers(("model/", "start/"))

    def layer(self, i, w):
        self.levers(f"layer{i}/", w)

    def rules(self):
        once, product = self.R.once, self.product
        with self.apart():
            for kind, gate, *more in self.lines:
                if kind == "word" and self.R.F.plan:
                    self.named(gate).load(self.R.F.program)
                elif kind == "off":
                    once.holds(product(gate))
                elif kind == "one":
                    once.holds(product(gate) - sum(map(self.named, more)))
                elif kind == "same":
                    once.holds(product(gate) * (product(more[0]) - product(more[1])))
                elif kind == "most":
                    once.room(product(gate) * (more[0] - product(more[1])), more[0])
