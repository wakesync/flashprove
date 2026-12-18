# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether committed weights and words in int lie in the ranges of spec/semantics/. Further words are taken as committed."""

from importlib import import_module

import numpy as np


class Facts:
    def __init__(self):
        self.broken, self.at = [], ""

    def holds(self, name, true):
        if not np.all(true) and self.at + name not in self.broken:
            self.broken.append(self.at + name)


def faults(m, opening):
    """The names of the facts that fail."""
    return import_module("reference.ranges." + m.get("range_check", "commit_proof")).faults(m, opening)
