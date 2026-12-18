# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""For references: within this context, Mamba walks a single slot by the rule that these settings give to several."""

from functools import partial
from unittest.mock import patch

from functions.menu.scan_far import closer_by, curves_of
from functions.super.steps import Scanning, walk


def alike(settings):
    curves = curves_of(closer := closer_by(settings))
    return patch.multiple(Scanning, finer=closer.get("scan", 0), walk=staticmethod(partial(walk, **curves)), **curves)
