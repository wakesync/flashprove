# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Proves that the bits which a binary root takes of the exact function's hashed tables fix all their planes."""

from exact import SMALL
from functions.exact.rules import Exact
from plan.unique import check_code, key

F = Exact(SMALL | {"layers": 2}).run()
for t in (t for t in F.tables if t.coded):
    check_code(t, tuple(tuple(map(key, rule)) for rule in t.entry_rules))
    print(f"{t.name}: {len(t.coded.coefs)} bits fix {t.width} planes")
