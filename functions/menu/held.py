# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Holds a member to the facts of the class's one-time proof (ranges.py), ahead of that proof.

    python3 -m functions.menu.held CLASS FOLDER

FOLDER is fill.py's. The facts are worked out on its words and weights. So is the room in the bytes of the sums of ints, which the proof leaves out. Files of over 2 GiB are left to the proof.
"""

import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from linecache import getline
from math import prod
from multiprocessing import get_context
from pathlib import Path
from traceback import extract_stack
from types import SimpleNamespace

import own  # ahead of torch, whose temporary folder it must see
import numpy as np
import torch

from functions.ints.known import Misfit
from functions.ints.settings import HEAD
from functions.menu import classes, required
from functions.menu.narrowed import Narrowed
from functions.menu.ranges import Ranges
from plan.check import largest, one_hot, read
from plan.once import LIMB, Once, limbs_for
from plan.rationals import rational
from plan.rooms import alive, masks_of
from plan.tensors import Axis, Leaf, Map, Public, Virtual, Weight, flat, own_sizes

LARGE, AT_ONCE = 2**31, 2**21


class Sizes(Virtual):
    """Those of its definition's entries."""


def live(axis):
    """Rules don't see the masks of an axis with one entry."""
    return alive(axis.size) if axis.size > 1 else 1


def weights_in(a):
    for leaf in {leaf for term in a.terms for leaf, _ in term.factors if leaf.reads}:
        yield from weights_in(leaf.definition) if isinstance(leaf, Virtual) else [leaf] * isinstance(leaf, Weight)


def whole(x):
    x = x.round().numpy()
    return x.astype(np.int64) if largest(x) < 2**62 else np.frompyfunc(int, 1, 1)(x)


def contracted(factors, kept):
    """Of (tensor, variables), two at a time. A variable is summed as soon as no later factor has it."""
    (x, on), *rest = factors
    for i, (y, others) in enumerate(rest or [(x.new_ones(()), ())]):
        later = {*kept, *(v for _, vs in rest[i + 1 :] for v in vs)}
        number, out = {v: n for n, v in enumerate(dict.fromkeys(on + others))}, tuple(
            v for v in dict.fromkeys(on + others) if v in later
        )
        x, on = torch.einsum(x, [*map(number.get, on)], y, [*map(number.get, others)], [*map(number.get, out)]), out
    return x, on


def exactly(factors, kept):
    """The same in whole numbers, with the smallest product first."""

    def joined(i, j):
        later = {*kept, *(v for k, (_, vs) in enumerate(factors) if k not in (i, j) for v in vs)}
        sizes = {v: n for x, vs in (factors[i], factors[j]) for v, n in zip(vs, x.shape)}
        return prod(sizes.values()), i, j, tuple(v for v in sizes if v in later), sizes

    factors = [(np.ones((), np.int64), ())] * 2 + factors
    while len(factors) > 1:
        n, i, j, out, names = min(joined(*pair) for pair in combinations(range(len(factors)), 2))
        (y, others), (x, on) = factors.pop(j), factors.pop(i)
        kind = np.int64 if largest(x) * largest(y) * n // prod(map(names.get, out)) < 2**63 else object
        number = [*names].index
        factors.append(
            (
                np.asarray(
                    np.einsum(
                        x.astype(kind), [*map(number, on)], y.astype(kind), [*map(number, others)], [*map(number, out)]
                    )
                ),
                out,
            )
        )
    [(x, on)] = factors
    return x.transpose([on.index(v) for v in kept])


class Values:
    """It stands in for plan.classed.Classed."""

    spelled, ordered = Once.spelled, Once.ordered

    def __init__(self, F, folder):
        self.F, self.folder, self.name, self.files, self.skipped = F, folder, "the ends", {}, set()
        self.paddings = folder and json.loads(Path(folder, "private.json").read_text())["config"]["padding"]
        F.rule, F.call, F.terms = self.holds, self.call, SimpleNamespace(evaluate=lambda a, on: (a, on))

    # Values

    def file(self, w):
        if w not in self.files:
            shape = alive(w.file.buffer.digits), *(alive(a.size) for a in w.axes)
            self.files[w] = (
                read(self.folder, w.name, self.paddings)
                if w.name in self.paddings
                else np.memmap(Path(self.folder, w.name), np.int8, "r")
            ).reshape(shape)
        return self.files[w]

    def leaf(self, leaf, cuts, seen):
        if (key := (leaf, *((x.start, x.stop) for x in cuts))) not in seen:
            if isinstance(leaf, Weight):
                digits = torch.from_numpy(np.array(self.file(leaf)[(slice(None), *cuts)]))
                seen[key] = sum(x.double() * 256**d for d, x in enumerate(digits))
            elif isinstance(leaf, Virtual):
                x = self.evaluate(leaf.definition, leaf.axes, cuts, seen, bool(leaf.reads))
                seen[key] = x.abs() if isinstance(leaf, Sizes) else x
            else:
                seen[key] = (one_hot(leaf.data, leaf.target) if isinstance(leaf, Map) else leaf.data)[(*cuts, ...)]
        return seen[key]

    def term(self, term, given, seen, rough):
        """On its variables among those given, as far as it is live; or None for 0."""
        cuts = {v: slice(0, alive(n) if n > 1 else 1) for v, n in own_sizes(term.factors).items()}
        cuts |= {v: slice(given[v].start, min(given[v].stop, x.stop)) for v, x in cuts.items() if v in given}
        if any(x.start >= x.stop for x in cuts.values()) or any(
            isinstance(w, Weight) and not all(alive(a.size) for a in w.axes) for w, _ in term.factors
        ):
            return None
        value = lambda leaf, vs: (self.leaf(leaf, tuple(map(cuts.get, vs)), seen), vs)
        small = [value(*factor) for factor in term.factors if not factor[0].reads]
        if not all(x.any() for x, _ in small):
            return None
        kept = tuple(v for v in given if v in cuts)
        if large := [value(*factor) for factor in term.factors if factor[0].reads]:
            summed = {v for _, vs in large for v in vs} - {*kept}
            along = [rough or bool(summed.intersection(vs)) for _, vs in small]
            large[1:1] = [(torch.tensor(x.astype(float)), vs) for (x, vs), on in zip(small, along) if on]
            x, on = contracted(large, kept)
            if rough:
                return x.permute([on.index(v) for v in kept]), kept
            small = [(whole(x), on), *(factor for factor, on in zip(small, along) if not on)]
        return exactly(small, kept), kept

    def evaluate(self, a, axes, cuts, seen, rough=False):
        """Whole numbers, or if rough those that floats hold."""
        shape = [x.stop - x.start for x in cuts]
        total = torch.zeros(shape, dtype=torch.float64) if rough else np.zeros(shape, object)
        for term in a.terms:
            if found := self.term(term, dict(zip(axes, cuts)), seen, rough):
                x, sizes = found[0], dict(zip(found[1], found[0].shape))
                x = x.reshape([sizes.get(v, 1) for v in axes])
                x = torch.as_tensor(x if torch.is_tensor(x) else x.astype(float)) if rough else x.astype(object)
                total[tuple(slice(sizes.get(v)) for v in axes)] += x * rational(term.coef)
        return total

    def pieces(self, a, axes):
        """Where all its terms are live, a part at a time."""
        if (weights := [*weights_in(a)]) and not self.reads:
            return
        if heavy := {
            w.name
            for w in weights
            if prod(alive(x.size) for x in w.axes) * alive(w.file.buffer.digits) > LARGE
            and w.commitment.name not in ("head", "embedding")
        }:
            return self.skipped.update(heavy)
        owns, most = [own_sizes(term.factors) for term in a.terms], max(
            (prod(alive(x.size) for x in w.axes) for w in weights), default=0
        )
        runs = []
        for axis in axes:
            n = min([live(axis), *(alive(own[axis]) for own in owns if own.get(axis, 1) > 1)])
            step = max(min(n, n * AT_ONCE // max(most, 1)), 1)
            most = most * step // max(n, 1)
            runs.append([slice(i, min(i + step, n)) for i in range(0, n, step)])
        for cuts in product(*runs):
            yield cuts, self.evaluate(a, axes, cuts, {})

    def values(self, a, axes=None):
        found = np.zeros([int(x.size) for x in axes or self.ordered(a)], object)
        for cuts, x in self.pieces(a, axes or self.ordered(a)):
            found[cuts] = x
        return found

    # Facts

    def refuse(self):
        said = next(
            x for x in reversed(extract_stack()) if x.filename != __file__ and x.name not in ("at_most", "holds")
        )
        words = " ".join(
            getline(said.filename, said.lineno + i).strip() for i in range(1 + 3 * said.line.endswith("("))
        )
        raise Misfit(
            f"{self.name} would fail the one-time proof at {Path(said.filename).parent.name}/{Path(said.filename).name}:{said.lineno}: {words[:120]}"
        )

    def between(self, a, least, most):
        if any(x.size and not least <= x.min() <= x.max() <= most for _, x in self.pieces(a, a.axes)):
            self.refuse()

    def holds(self, a):
        any(isinstance(leaf, Sizes) for term in a.terms for leaf, _ in term.factors) or self.between(a, 0, 0)

    def room(self, a, most):
        for unit in (x for x in a.axes if x.size == 1 and masks_of(x.size)):
            a = a * self.mask(unit.size, unit)
        self.between(a, 0, 2 ** (LIMB * limbs_for(most)) - 1)

    def within(self, a, least, most):
        if not isinstance(a, Weight):
            return self.room(a - least, most - least), self.room(most - a, most - least)
        if (
            not (self.reads and all(alive(x.size) for x in a.axes))
            or self.file(a).size > LARGE
            and a.commitment.name not in ("head", "embedding")
        ):
            return
        digits = self.file(a).reshape(alive(a.file.buffer.digits), -1)
        for first in range(0, digits.shape[1] * (256 ** len(digits) // 255 * 128 > min(-least, most + 1)), AT_ONCE):
            x = sum(
                torch.from_numpy(np.array(digit[first : first + AT_ONCE])).int() << 8 * d
                for d, digit in enumerate(digits)
            )
            least <= x.min() and x.max() <= most or self.refuse()

    def secret(self, word, from_limbs=False):
        return word

    def mask(self, n, axis=None):
        return Public(
            (axis or Axis(f"all{int(n)}", int(n), kept=True),),
            1 * (np.arange(int(n)) < min((m.live for m in masks_of(n)), default=int(n))),
        )

    def stored(self, w, a, axes, *_):
        return Virtual(w.name, a, flat(axes))

    def size(self, a, most):
        return Sizes("sizes", a, a.axes)

    def limbs(self, x, axes, count, width):
        limbs = Public(
            (limb := Axis(f"limb{count}", count, kept=True), *axes),
            [x >> width * i & 2**width - 1 for i in range(count)],
        )
        limbs.limb = limb
        return limbs

    def call(self, name, args, reads, writes):
        """The root of each head's matrix, as functions/ints/model.py takes it."""
        unit, matrix = 1 << args["bits"], self.values(*reads["matrix"]).astype(float)
        root, failed = torch.linalg.cholesky_ex(torch.tensor(matrix.reshape(-1, HEAD, HEAD) + np.eye(HEAD) * unit))
        failed.any() and self.refuse()
        self.root = root.round() + unit

    def number(self, array, axes, most):
        (root := Leaf("root", axes, ["advice"])).data = self.root.reshape([int(a.size) for a in axes])
        return root


class Held(Ranges):
    def __init__(self, settings, model, folder):
        self.folder = folder
        super().__init__(settings | {"held_digits": True}, model, None, trial=True, plan=False)

    def schedule(self):
        ends = self.ends()
        Held.once = once = Values(self.F, self.folder)
        for family in self.families.values():
            family.once = once
        self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
        layers = [self.layer(i) for i in range(self.settings["layers"])]
        weights = self.weights(layers)
        self.narrowed = narrowed = Narrowed(self, layers, strict=True)

        def state(i):
            once.name, once.files = f"layer {i}" if i >= 0 else "the ends", {}
            if i < 0:
                return self.state_model(ends), narrowed.model(ends)
            for m in (m for m in layers[i] if m.lives):
                m.state(weights[i][m.family])
            narrowed.layer(i, weights[i])

        once.reads = False
        state(-1)  # It names words that the layers read.
        once.reads, Held.part = True, state
        with ProcessPoolExecutor(
            min(len(os.sched_getaffinity(0)), 16), get_context("fork"), torch.set_num_threads, [1]
        ) as pool:
            once.skipped = set().union(*pool.map(stated, range(-1, len(layers))))
        once.name = "the sizes"
        self.state_switches(layers)
        narrowed.rules()
        if why := next(required.passed(self.settings), None):
            raise Misfit(f"it breaks the class's line {why}")


def stated(i):
    Held.part(i)
    return Held.once.skipped


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    try:
        held = Held(classes.listed(sys.argv[1]), json.loads(Path(sys.argv[2], "model.json").read_text()), sys.argv[2])
    except (Misfit, AssertionError) as reason:
        sys.exit(f"It doesn't fit: {reason}")
    print(f"The facts hold. {len(held.once.skipped)} large files are left to the proof.")
