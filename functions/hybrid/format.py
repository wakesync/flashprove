# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hybrid function's numbers: those of ../exact, and of the new kinds."""

import re

from functions.exact import format as exact
from functions.exact.format import *
from functions.hybrid import experts_format, scan_format

SITES = SITES | experts_format.SITES | scan_format.SITES
WORDS = WORDS | experts_format.WORDS | scan_format.WORDS
KNOWN_SITES |= SITES


def layers_of(blocks):
    return re.findall(r"[M*][GE]?|[GE]", blocks)


def config():
    return exact.config(SITES) | experts_format.CONFIG | scan_format.CONFIG
