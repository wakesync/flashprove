# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the families of kinds share. A kind's view of its family has its own slots, which are all live or none. See FUNCTION.md."""

from copy import copy

import numpy as np

from plan.rooms import masks_of, meet
from plan.tensors import Ones, Tensor, Virtual, among, flat, size

ROWS = 256  # the most in a place


class Family:
    def join(self, menu, family):
        self.menu, self.F, self.family, self.is_open = menu, menu.F, family, menu.is_open
        for name in "slot span pos keyspan key two three D T position listed".split():
            setattr(self, name, getattr(menu, name))
        self.token, self.keys, self.lives, self.unit = (
            self.T[1:],
            (self.keyspan, self.key),
            menu.model["family"] == family,
            None,
        )

    def axis(self, name, key, grain=1, mask=None, live=None):
        return self.menu.axis(name, key, grain, mask, live if self.lives else 0, self.family)

    def in_parts(self, name, key, grain, mask=None, live=None):
        return self.menu.in_parts(name, key, grain, mask, live if self.lives else 0, self.family)

    def kinds(self, name, switches):
        """A view for each kind. An open program has none for those that are off, and no program for those that the class cuts."""
        views = {kind: self.on(name, kind, on) for kind, on in switches.items()}
        for whole, *parts in () if self.is_open else self.PARTS:
            self.F.part_of |= {
                x: y for part in parts if views[part] for x in masks_of(views[part].unit) for y in masks_of(views[whole].unit)
            }
        return views

    def on(self, name, kind, on):
        if f"{name}/{self.family}/{kind}" in self.menu.cut:
            assert not on, f"the class has no {kind} in {name}"
            return None
        if self.is_open and not on:
            return None
        m = copy(self)
        m.name, m.lives = name, bool(on)
        if not self.is_open:
            m.unit = self.menu.switch(f"{name}/{self.family}/{kind}", on)
            m.slot = self.menu.slot.sized(self.menu.like(m.unit, int(self.menu.slot.size)))
            m.T = (self.F.card, m.slot, *self.position)
            m.token = m.T[1:]
        return m

    def has(self, kind):
        """1 if the layer's kind is on, for one-time programs."""
        return self.menu.has(f"{self.name}/{self.family}/{kind}")

    def state_masks(self, once):
        """Identities on a layer's own masks."""

    def local(self, a):
        """A tensor of other kinds, but only where this one is live."""
        if self.is_open or not isinstance(a, Tensor):
            return a
        if isinstance(a, Virtual) and a.array:
            return self.F.local(a, self.slot)
        among(a.axes, [self.slot])
        return Virtual("local", a, tuple(self.slot if x == self.slot else x for x in a.axes))

    def switch(self):
        """1 if the kind is on, as a tensor on the slots."""
        return 1 if self.is_open else Ones(self.slot)

    def owned(self, on):
        """The axes of a tensor of weights, which is empty if the kind is off."""
        on = flat(on)
        if self.is_open:
            return on
        i = next(i for i, a in enumerate(on) if a in self.menu.roomy)
        return (*on[:i], on[i].sized(meet(on[i].size, self.menu.like(self.unit, int(on[i].size)))), *on[i + 1 :])

    def first_slot(self, features, width):
        """The last features are slots, with no room among them: a power of two of them, or 12."""
        fits = (
            lambda on: size(on) * width <= ROWS
            and (size(on).bit_count() < 2 or size(on) == 12)
            and not any(a in self.menu.roomy for a in on)
        )
        return next((i for i in range(len(features)) if fits(features[i:])), len(features))

    def count(self, on):
        """Each entry's number, as the rooms have it."""
        on = flat(on)
        rooms = [self.menu.roomy.get(a, int(a.size)) for a in on]
        return self.F.public(on, np.arange(np.prod(rooms)).reshape(rooms)[tuple(slice(int(a.size)) for a in on)])
