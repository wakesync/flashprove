# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Patterns whose expressions are public (spec/ENDS.md section 10)."""

from base64 import b64decode, b64encode
from math import gcd

import numpy as np

from functions.ends import patterns
from functions.ends.patterns import STATES
from plan.filed import Filed
from plan.thin import digest
from statement.regex import parse


def parts(x):
    match x:
        case "symbols", ranges:
            return (frozenset(b for low, high in ranges for b in range(low, high + 1)),)
        case "anchor", condition:
            return (("at", condition),)
        case "sequence", first, second:
            return parts(first) + parts(second)
        case "choice", first, second:
            return (("any of", (parts(first), parts(second))),)
        case "repeated", body, least, most:
            return patterns.repeated(parts(body), least, most)
    return ()


def pattern(expression):
    """The language's reading of the text, for patterns.py."""
    if not (tree := parse(expression)):
        raise ValueError(f"{expression!r} is outside the language")
    patterns.automaton(whole := parts(tree))
    return whole


def written(tokens):
    """The file of the tokens' bytes. Control tokens aren't in it."""
    return b"".join(b"%s %d\n" % (b64encode(text), number) for number, text in sorted(tokens.items()) if text)


def steps(expressions, joined, file, lines):
    """On (token, pattern, state), with zeros for the secret patterns."""
    tokens = {int(number): b64decode(text, validate=True) for text, number in map(bytes.split, file.splitlines())}
    assert written(tokens) == file and 0 <= min(tokens) and max(tokens) < lines
    out, control = np.zeros((lines, len(expressions), STATES), np.int8), np.isin(range(lines), [*tokens], invert=True)
    for i, x in enumerate(expressions):
        if x is not None:
            out[:, i] = patterns.table([pattern(x)], tokens, lines, joined[i])[:, 0]
    return out, control


def tie(F, shape, w, folder):
    """Writes the steps as they are committed, and joins that they are."""

    def laid(a):
        for rows, room in (-1, pitch), (1, row.size * columns), (row.size, length):
            a = a.reshape(cards, *(rows, -1) if rows > 0 else (-1, width))
            a = np.pad(a, [(0, 0), (0, 0), (0, room - a.shape[2])])
        return a

    def kinds(on_row, on_col):
        on_row = on_row.slice("row", 0, len(of_row))
        for i, kind in enumerate(masks):
            a = p.sum("row", on_row, p.const(1 * (of_row == i), row=on_row.size)) if len(masks) > 1 else on_row
            b = (
                p.sum("run at", on_col.split("col", run=kind.size, at=32), p.const(1 - kind, run=kind.size)).reshape(
                    col=unit
                )
                if kind.any()
                else on_col
            )
            yield a, b

    p, cards, (_, row), length, (lines, width, pitch, columns) = (
        F.program,
        F.card.size,
        w.rows,
        shape["length"],
        shape["steps"],
    )
    expressions = [x if x is None else bytes.fromhex(x).decode() for x in shape["expressions"]]
    assert (
        digest(file := (folder / shape["token_bytes"]).read_bytes()) == shape["token_bytes"]
    ), "these are other tokens"
    table, control = steps(expressions, shape["joined"], file, lines)
    assert control[shape["start"]].all(), "the first token has a text"
    assert not (table[shape["start"], :, 0] & 127).any(), "the first token counts as text"
    token, unit = np.repeat(np.int8([x is None for x in expressions]), STATES), gcd(2**13, length)
    # One mask serves all rows.
    secret = (
        laid(np.resize(token, table.size))[0]
        if gcd(unit, width, pitch, columns) % token.size
        else np.resize(token, row.size * length)
    )
    assert gcd(unit, pitch, columns) % 32 == 0
    masks, of_row = np.unique(secret.reshape(-1, unit // 32, 32)[..., 0], axis=0, return_inverse=True)
    table = np.pad(laid(table).reshape(cards, -1, unit), [(0, 0), (0, odd := len(of_row) % 2), (0, 0)]).tobytes()
    (folder / (name := digest(table))).write_bytes(table)
    Filed(F.engine, name, len(of_row) + odd, unit).tie(
        w.commitment.handle, w.part, kinds, w=w, masks=masks, of_row=of_row
    )
