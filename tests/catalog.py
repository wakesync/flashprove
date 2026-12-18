# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The pages have the tables of statement/catalog.txt, and the semantics name each constructor, field and word. spec/TAKEN.md has the single values of schemes.py. With a part's name it prints that table."""

import re
import sys
from itertools import groupby
from pathlib import Path

from statement.schemes import OFFERED

ROOT = Path(__file__).resolve().parent.parent
SAID = dict(fmt="format", fmts="list of formats", var="variable", size0="size from 0", text="string", automaton="private(..)", keys="list of Key")
SAID |= dict(any_token="any_token(..)", levels="list of nat and any", shown="list of words", taps="tap, list of taps")
PAGES = dict(constraints="CONSTRAINTS", protocol="PARAMETERS", formats="LANGUAGES")
MEANT = dict(
    int_transformer="int_transformer class",
    int_hybrid="int_hybrid class",
    int_general="int_general int_transformer class",
    bf16="bf16 bf16_long bf16_mixed",
    require="class",
    constraints="constraints",
)
_, *parts = re.split(r"^\[(\w+)]\n", (ROOT / "statement/catalog.txt").read_text(), flags=re.M)


def constructors(text):
    for name, _, rest in (line.partition(" ") for line in text.replace("\n  ", " ").strip().splitlines()):
        yield name, re.findall(r"([\^~]?)(\w+): ([^;=]+?)(?: = ([\w()-]+))?(?:;|$)", rest)


def said(types, default):
    form = lambda x: SAID.get(x) or re.sub(r"^(u?)i?(\d+)", r"\1int(\2)", x.strip(".").replace(",", ", "))
    own = ", ".join(form(x) for x in types.split() if x != "|") + ", a choice" * ("|" in types)
    return own + {"": "", "-": ", optional"}.get(default, f" = {default}")


def table(text):
    yield "| constructor | fields |\n|-|-|"
    for name, fields in constructors(text):
        keys = lambda some: ", ".join(key + {"^": " (first)", "~": " (by variant)"}.get(mark, "") for mark, key, *_ in some)
        runs = (keys(some) + f": {said(*x)}" * (x[0] != "layers") for x, some in groupby(fields, lambda x: x[2:]))
        yield f"| {name.replace('automaton', 'private(..) in pattern')} | {'; '.join(runs)} |".replace("  |", " |")


line = lambda x: ", ".join(x[0].split()) + (" set" if x[2] == "True" else f" = {x[2].replace(' | ', ' or ')}")
single = [f"- *{road}:* {' - '.join('; '.join(line(y.partition(' = ')) for y in z.splitlines()) for z in x.split(2 * chr(10)))}" for road, x in OFFERED.items()]
print(*single * (sys.argv[1:] == ["single"]), sep="\n", end="")
assert sys.argv[1:] or "\n".join(single) + "\n\n" in (ROOT / "spec/TAKEN.md").read_text()
for part, text in zip(parts[::2], parts[1::2]):
    if sys.argv[1:]:
        part == sys.argv[1] and print(*table(text), sep="\n")
        continue
    assert "\n".join(table(text)) + "\n\n" in (ROOT / f"spec/{PAGES.get(part, 'MODELS')}.md").read_text(), part
    if all(map(Path.exists, pages := [ROOT / f"spec/semantics/{x}.md" for x in ("README", *MEANT.get(part, "none").split())])):
        known = {*re.findall(r"\w+", "".join(map(Path.read_text, [*pages, ROOT / "spec/semantics/constraints.md"])))}
        words = {y for name, fields in constructors(text) for x in [(name,), *fields] for y in re.findall(r"^\w+$|\w+(?=\.)", "\n".join(x[:3]), re.M)}
        lost = {x for x in words - known - SAID.keys() - {"pos", "nat", "big", "flag"} if not re.fullmatch(r"[ui]\d+", x)}
        assert not lost, (part, lost)
sys.argv[1:] or print("ok")
