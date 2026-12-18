# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof that the committed weights have the format of format.py.

    python3 -m functions.super.ranges PROGRAM [setting=value ...]

The program reads the commitments of the setup program.
"""

import sys
from math import prod

import numpy as np

from functions.super.format import *
from functions.super.rules import SUPER, Super, engine, settings
from plan.once import Once
from plan.tensors import flat, size


class Ranges(Super):
    def __init__(self, config, **options):
        super().__init__(config | {"safeguard": None}, **options | {"once": True})

    def schedule(self):
        F, self.once = self.F, Once(self.F)
        ends, lines = self.ends(), {}
        for kinds, w in zip(self.layers, self.weights()):
            lines |= {
                w[key]: (key, on, w.get(key + "_scale", 1)) for kind in kinds for key, on in self.shapes[kind].items()
            }
        if ends:
            used = F.public(ends.V, 1 * (np.arange(size(ends.V)) < ends.used)) - ends.head.get("unused", 0)
            lines |= {
                ends.embedding["lines"]: ("embedding", [self.D]),
                ends.head["lines"]: ("head", [ends.inputs], 1, used),
            }
        for commitment in list(F.commitments):
            with F.tag(commitment.name):
                F.fetch(commitment)
                F.wait(commitment)
                for w in commitment.values():
                    if w.name == "head/unused":  # Token 0 is used.
                        self.once.within(w, 0, 1)
                        F.rule(w.at({w.axes: 0}))
                    else:
                        self.state(w, *lines[w])
                    if w.name.endswith("/floor"):
                        self.skips_fit(w, commitment[w.name.replace("floor", "skip")])
        self.once.prove()

    def skips_fit(self, floor, skip):
        """The skip over the gain fits its planes at every level from the floor on."""
        once = self.once
        bits = once.limbs(once.values(floor), once.ordered(floor), 4, 1)
        self.F.rule(floor - once.spelled(bits, 1))
        most = (GAIN.steps[0] << SKIP_BITS + SKIP - 2 * BC_UNIT - GAIN_OCTAVES - GAIN.bits) - 1
        most *= prod(1 + (2**2**i - 1) * bits.at({bits.limb: i}) for i in range(4))
        for sign in 1, -1:
            once.room(most + sign * skip, 2**25)

    def state(self, w, key, shape, scale=1, used=1):
        """A line is the last part of a tensor's shape. Unused lines have the bound 0."""
        once, (digits, kind, bound, _), line = self.once, WEIGHTS[key], flat(shape[-1])
        least, most = (256**digits // 255 * x for x in (-128, 127))
        if kind == "count":
            once.within(w, 0, bound)
        elif digits == 3 and kind != "entry":  # There are 2^24 values, so four limbs of six bits show both ends.
            F, once.sizes[w] = self.F, -least
            F.rule(w - least - once.spelled(once.limbs(once.values(w - least), once.ordered(w), 4, 6), 6))
        else:
            once.within(w, *(max(least, -bound), min(most, bound)) if kind == "entry" else (least, most))
        if kind == "length":
            once.room(-(w * w).sum(line) + used * bound**2, bound**2)
        if kind == "scaled":
            self.F.fetch(scale), self.F.wait(scale)
            once.room(-(w * w).sum(line) * scale * scale + bound**2, bound**2)
        if kind == "total":
            sizes = once.size(w, -least)
            self.F.rule(sizes * sizes - w * w)
            once.within(sizes.sum(line) * scale, 0, bound)


if __name__ == "__main__":
    config = SUPER | settings(sys.argv[2:])
    F = Ranges(config, toy=False, **engine(config)).F
    F.finish(sys.argv[1])
    print(F.report())
