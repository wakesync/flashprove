# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the one-time proof shows of a model's weights and words (FUNCTION.md)."""

import numpy as np

from functions.gained.format import *
from functions.gained.rules import Gained
from plan.tensors import Ones, flat


class GainedRanges(Gained):
    def at_most(self, a, b, bits):
        self.once.room(self.menu.is_on(self.unit) * (b - a), 2**bits - 1)

    def state_model(self, cap, capped):
        """Returns the squared length of the head's input, if logits aren't capped."""
        width, (cos, sin) = self.menu.entries(self.D), self.angles
        self.at_most(self.count, width, 14)
        self.at_most(width, 2 * self.count, 15)
        self.at_most(cos * cos + sin * sin, (AMPLITUDE + 1) ** 2, 21)
        self.once.holds(capped * (1 - self.menu.is_on(self.unit)))
        self.at_most(capped * cap * HEAD_RMS**2 * width, 4**CAP_TOTAL, 2 * CAP_TOTAL + 1)
        return self.menu.is_on(self.unit) * (1 - capped) * HEAD_RMS**2 * width

    def state(self, w):
        once, D = self.once, self.D
        [(_, shapes)] = self.declared()
        for key, on in shapes.items():
            (digits, form, bound, _), x = WEIGHTS[key], w[key]
            once.within(x, *((0, bound) if form == "entry" else (256**digits // 255 * n for n in (-128, 127))))
            if form == "length":
                inputs = {"o": (self.query, *self.heads), "down": self.N}.get(key, D)
                once.room(bound**2 - self.menu.entries(inputs) * (x * x).sum(flat(on[-1])), bound**2)
        for key in "o", "down":
            gain, weight, target = (
                self.word(key + "/gain", D),
                self.word(key + "/weight", D),
                self.word(key + "/target"),
            )
            self.at_most(gain * gain, LOOSE * self.count * weight, 41)
            self.at_most(weight.sum(D), TOTAL_WEIGHT, 33)
            self.at_most(target * target, 4 ** (GROWTH - 1) * self.word(key + "/least"), 2 * TARGET + 1)
            self.at_most(self.word(key + "/least"), self.word(key + "/epsilon"), 2 * LOUD)
        for key in "qkv":
            self.at_most(LEAST_WEIGHT * Ones(self.part), self.word(key + "/head_weight", self.C), 20)
        once.holds(self.pick().sum(self.kind) - self.menu.is_on(self.unit))

    def needs_entries(self):
        yield self, (self.D[0], self.query, self.heads[0], self.part, self.N[0], self.fold)

    def state_masks(self, once):
        """Keys more than half a slot back share tiles with the last fold, and are hidden without it."""
        spans, full = self.span.size, self.menu.full(self.fold)
        past, last = self.past(), once.mask(self.fold.size, full).at({full: spans // 2})
        far = self.F.public(past.axes, 1 * (np.arange(spans) >= spans // 2))
        once.holds(self.menu.is_on(self.unit) * (1 - last) * far * (1 - past))
