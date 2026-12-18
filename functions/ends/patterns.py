# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Turns regular expressions on a text's bytes into the safeguard's table of steps (spec/ENDS.md section 6).

    python3 -m functions.ends.patterns WEIGHTS LINES VOCABULARY PATTERN...

Each line of VOCABULARY has a token's bytes in base64 and its number. LINES is the embedding's.
"""

import re
import sys
from base64 import b64decode
from functools import cache
from pathlib import Path

import numpy as np

import own

STATES, CONTROL, ENDS = 64, 256, -128  # A step has ENDS if a match ends where the text does.
KINDS = ["word" if re.match(rb"\w", bytes([b])) else "other" for b in range(256)] + ["control"]
ANCHORS = dict(
    AT_BEGINNING="piece_start",
    AT_BEGINNING_STRING="text_start",
    AT_END="piece_end",
    AT_END_STRING="piece_end",
    AT_BOUNDARY="word_boundary",
    AT_NON_BOUNDARY="not_word_boundary",
)


def holds(condition, before, after):
    """As in spec/semantics/constraints.md, which lacks piece_end."""
    left, right = before == "word", after == "word"
    return dict(
        text_start=before == "edge",
        piece_start=before in ("edge", "control"),
        text_end=after == "edge",
        piece_end=after in ("edge", "control"),
        word_start=right > left,
        word_end=left > right,
        word_boundary=left != right,
        not_word_boundary=left == right,
    )[condition]


def parsed(nodes, state):
    """A sequence of parts. Each is a set of symbols, ("any of", sequences), ("repeat", sequence) or ("at", condition)."""
    parts = ()
    for op, arg in nodes:
        if op.name in ("LITERAL", "NOT_LITERAL", "ANY", "IN"):
            one = re._compiler.compile(re._parser.SubPattern(state, [(op, arg)]))
            parts += (frozenset(b for b in range(256) if one.match(bytes([b]))),)
        elif op.name == "BRANCH":
            parts += (("any of", tuple(parsed(branch, state) for branch in arg[1])),)
        elif op.name == "SUBPATTERN" and not any(arg[1:3]):
            parts += parsed(arg[3], state)
        elif op.name in ("MAX_REPEAT", "MIN_REPEAT"):
            parts += repeated(parsed(arg[2], state), arg[0], None if arg[1] == re._parser.MAXREPEAT else arg[1])
        elif op.name == "AT" and not state.flags & re.M:
            parts += (("at", ANCHORS[arg.name]),)
        else:
            raise ValueError(f"a pattern can't have {op.name}")
    return parts


def repeated(body, least, most):
    return body * least + ((("repeat", body),) if most is None else (("any of", ((), body)),) * (most - least))


@cache
def spread(sequences, *beside):
    """All that these can become without reading a symbol, between two of these kinds."""
    seen, left = set(), list(sequences)
    while left:
        if (x := left.pop()) not in seen:
            seen.add(x)
            match x:
                case [("any of", branches), *_]:
                    left += [branch + x[1:] for branch in branches]
                case [("repeat", body), *_]:
                    left += body + x, x[1:]
                case [("at", condition), *_]:
                    left += [x[1:]] * holds(condition, *beside)
    return frozenset(x for x in seen if not x or isinstance(x[0], frozenset))


@cache
def automaton(whole):
    """For each state and symbol the next state, plus STATES if a match is found; and for each state ENDS or 0. A match may begin anywhere."""
    if isinstance(whole, bytes):
        whole = parsed(tree := re._parser.parse(whole), tree.state)
    states, steps = {("edge", frozenset([whole])): 0}, []
    while len(steps) < len(states) < 2**12:
        before, begun = [*states][len(steps)]
        steps.append(row := [])
        for b, kind in enumerate(KINDS):
            now = spread(begun, before, kind)
            after = frozenset([whole, *(x[1:] for x in now if x and b in x[0])])
            found = () in now or all(() in spread(after, kind, x) for x in ("edge", "word", "other"))
            row.append(
                -1 if found else states.setdefault((kind, after), len(states))
            )  # After a match, any state will do.
    ends = np.array([() in spread(begun, before, "edge") for before, begun in states])

    # States that no text tells apart become one (Moore).
    steps, kind, count = np.array(steps), np.zeros(len(states), int), 0
    while count <= kind.max() and len(steps) == len(states):
        count, rows, numbers = kind.max() + 1, np.where(steps < 0, -1, kind[steps]), {}
        kind = np.array([numbers.setdefault((end, row.tobytes()), len(numbers)) for end, row in zip(ends, rows)])
    if not 0 < count <= STATES:
        raise ValueError("the pattern needs too many states")
    table = np.zeros((STATES, CONTROL + 2), np.int8)
    table[kind] = np.c_[np.where(rows < 0, STATES, rows), ENDS * ends]
    return table[:, :-1], table[:, -1]


def table(patterns, tokens, lines, joined=True, parting=()):
    """The same for each token, pattern and state. A token without text keeps the state if the text is joined, so it can't hide a match, unless it is among 'parting'."""
    texts = {number: tokens.get(number) or [CONTROL] * (not joined or number in parting) for number in range(lines)}
    steps, numbers = np.zeros((lines, len(patterns), STATES), np.int8), [
        number for number, text in texts.items() if text
    ]
    steps[:], read = np.arange(STATES), 0
    while numbers:
        letters = np.array([[texts[number][read]] for number in numbers])
        for i, pattern in enumerate(patterns):
            steps[numbers, i] = steps[numbers, i] & STATES | automaton(pattern)[0][steps[numbers, i] % STATES, letters]
        read += 1
        numbers = [number for number in numbers if len(texts[number]) > read]
    for i, pattern in enumerate(patterns):
        steps[:, i] |= automaton(pattern)[1][steps[:, i] % STATES]
    return steps


def anchored(pattern):
    return "('at', " in repr(parsed(tree := re._parser.parse(pattern), tree.state))


MADE_UP = rb"(?i)\d{3}[A-C]\d{4}\D", rb"(a[0-3]+|[e-f]{2}).{0,3}7"


def made_up(lines, patterns=MADE_UP):
    """Each token's text is its number in hex."""
    return table(patterns, {number: b"%x" % number for number in range(lines)}, lines)


if __name__ == "__main__":
    folder, lines, vocabulary, *patterns = sys.argv[1:]
    tokens = {int(number): b64decode(text) for text, number in map(str.split, open(vocabulary))}
    table([pattern.encode() for pattern in patterns], tokens, int(lines)).tofile(Path(folder, "safeguard/steps"))
