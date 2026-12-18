# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The language of protocol parameters (spec/PARAMETERS.md)."""

from statement.values import Names, get, node, small


def read(items):
    return node("protocol", [(key, small(x, Names("protocol"))) for key, x in items], Names("protocol"))


def setting(par, key):
    """Of the parameters or their commitment."""
    return get(par if key in dict(par[2]) else get(par, "commitment"), key)
