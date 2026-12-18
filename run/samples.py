# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rows of tokens for a converter, and other rows on which the result is scored.

    python3 -m run.samples TEXT OUT [OWN]

writes OUT/steer.json, a list of rows, and OUT/held.json, such lists by kind. TEXT is run/text.py's folder. The rows have the chat form and the checkpoint's own numbers.
The texts that steer are run/steering.txt and a third of the other languages in run/samples.txt: a change there changes the converted weights.
Held are the rest of that file, run/prompts.py and this tree's licences, pages and code. No reply is the model's own, and AI agents typed all but the licences.
OWN has a JSON string a line, in turn a prompt and its reply. A third of its pairs steer in place of the tree's, and the others are held as the kind "own".
"""

import json
import sys
from itertools import islice
from pathlib import Path

from run.prompts import ASKS, THOUGHT
from run.text import Chat

ROOT = Path(__file__).resolve().parent.parent
FILES = {
    "prose": "LICENSE licenses/*.txt guide/*.md spec/[EHLPS]*.md",
    "code": "run/*.py plan/[a-m]*.py verifier/src/*.rs cpu/*.cpp",
}
STEER, HELD, OWN = dict(chat=3, prose=2, code=2, languages=1), dict(chat=6, prose=4, code=4, languages=2), 8
GO_ON = "Continue this text.\n\n"


def pieces(text, size):
    """Runs of whole lines, behind the head."""
    run = ""
    for line in text.splitlines(True)[2:]:
        if len(run := run + line) >= size:
            yield run.strip("\n")
            run = ""


def texts(held):
    """For each kind its pairs of prompt and reply. Files take turns."""

    def taking_turns(kind, size):
        files = [[*pieces(path.read_text(), size)] for name in FILES[kind].split() for path in sorted(ROOT.glob(name))]
        return [own[i] for i in range(max(map(len, files))) for own in files if i < len(own)]

    pair, parted = lambda x: tuple(x.strip("\n").split("\n", 1)), lambda x: (GO_ON + x[: len(x) // 8], x[len(x) // 8 :])
    english, others = (
        [*map(pair, part.strip().split("\n\n"))] for part in (ROOT / "run/samples.txt").read_text().split("\n\n\n")
    )
    found = {"languages": [x for i, x in enumerate(others) if bool(i % 3) == held]}
    if not held:
        for kind, x in map(pair, (ROOT / "run/steering.txt").read_text().split("@@ ")[1:]):
            found.setdefault(kind, []).append(pair(x) if kind == "chat" else parted(x))
        return found
    return (
        found
        | {kind: [*map(parted, taking_turns(kind, 6000))] for kind in FILES}
        | {"chat": english + [*zip((ASKS + THOUGHT) * 4, taking_turns("prose", 600)[::-1])]}
    )


def filled(chat, pairs, length):
    """Each row is a chat that goes on until it has this length."""
    row, other, gap = [], dict(zip(chat.moved, chat.moved[::-1])), "" if chat.reply else "\n\n"
    for asked, said in pairs:
        try:
            row = chat.prompt(gap * bool(row) + asked, before=row) + chat.encode(
                gap * (not asked.startswith(GO_ON)) + said
            )
        except ValueError:
            continue
        if len(row) >= length:
            yield [chat.own_start, *(other.get(x, x) for x in row[1:length])]
            row = []


def rows(chat, own=(), length=1024):
    """The rows that steer, and those that are held. Chats or prose stand in where a kind has too little text."""
    pairs, found = [*zip(own[::2], own[1::2])], []
    for held, counts in enumerate((STEER, HELD)):
        given = texts(held)
        found.append(
            {
                kind: [*islice(filled(chat, given[kind] + given["prose" if held else "chat"][::-1], length), n)]
                for kind, n in counts.items()
            }
        )
    steer = [*filled(chat, pairs[::3], length), *(row for kind in found[0].values() for row in kind)][
        : sum(STEER.values())
    ]
    kept = [*islice(filled(chat, (x for i, x in enumerate(pairs) if i % 3), length), OWN)]
    if own and not kept:
        sys.exit(f"The sample texts are too short: two thirds of them don't fill a row of {length} tokens.")
    return steer, found[1] | ({"own": kept} if kept else {})


def read(path):
    return [*map(json.loads, Path(path).read_text().splitlines())] if path else []


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[2:]:
        sys.exit(print(__doc__) or 3 * ("-h" not in sys.argv))
    Path(sys.argv[2]).mkdir(parents=True, exist_ok=True)
    for name, made in zip(("steer", "held"), rows(Chat(sys.argv[1]), read(*sys.argv[3:] or [None]))):
        with open(Path(sys.argv[2], f"{name}.json"), "x") as file:
            json.dump(made, file)
