# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The rules of a class's require lines (statement/required.py). Toys may lack masks on groups, which then count 1."""

from functools import cache
from math import prod

from plan.rooms import Mask, Size, coarser
from plan.tensors import Axis
from statement import required


def made(name):
    assert name in Mask.made or name.endswith("_groups"), name
    return Mask.made.get(name)


def state(R):
    @cache
    def count(name, n):
        if not (m := made(name)):
            return 1
        axis = Axis(f"all{(m := coarser(m, n) if n > 1 else m).room}", m.room, kept=True)
        return R.once.mask(Size(m.room, m.live, parts=((frozenset([m]), m.room, m.live),)), axis).sum(axis)

    for _, most, terms in required.lines(R.settings):
        R.once.room(most - sum(k * prod(count(*x) for x in masks) for k, *masks in terms), most)


def passed(c):
    """The lines that the masks made last break."""
    return required.passed(c, lambda name: getattr(made(name), "live", 1))
