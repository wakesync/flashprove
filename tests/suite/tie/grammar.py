# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The text form of schedules and plans, for reduce.cpp. The types are read from Lean's source, and the few forms that aren't their plain print follow lean/KL/Parse.lean, Klp.lean and Sheet.lean."""

import re

TYPES = dict(
    Syntax="Var Aff Head Term Claim Rw Step Name",
    ShortDeal="Lot",
    Math="Made Code Parts",
    Short="Tap Tier Strand Sieve Lots Lotted Slide",
    Rule="Close Near Word Debt Props Table Law Listed Fact Joined Guest Starred Cross Exact Unfold Third Rule",
    Bin="Let Over Folded Shelf Extent Ruled Chart Ghost Luck Span Bounds Netted",
    FoldMath="Lap Halving Halvings",
    Half="Halved Slopes",
    Kernel="Move",
    Sheet="Given",
    Plan="Block How Back Why Act Item Solve",
    FastPlan="Cue",
    Tail="TailCert Piece Tail Hope Toss",
)
SHARED = "Factor", "Term", "Claim", "Table", "Law"
SHAPES, TOSS = "List (ℕ × List ℕ)", "Option ℕ × List ℕ × List (ℕ × ℕ × Made)"
SUMMED = f"ℕ × ℕ × ℕ × ℕ × List Piece × {TOSS} × Var × Var × List Var × ℤ × TailCert"
OWN = {
    "ℚ≥0": ("seq", *"ℕℕ"),
    "Factor!": ("seq", "Head", "List Aff"),
    "FoldCode": ("seq", *"ℕ" * 5),
    "Cert": ("seq", *"ℕ" * 8),
    "Root": ("skips", 9),
    "Lain": ("skips", 16),
    "Part": ("part", f"{SHAPES} × {SHAPES} × List Table × List Law × List Props", "ℕ × Code"),
    "MatKind": ("matkind", "ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ", "ℕ × List ℕ"),
    "Hope": ("hope", SUMMED, f"{SUMMED} × {TOSS}", "Tail", "Hope!"),
}
TOPS = dict(
    head="ℕ × Code × ℕ × ℕ × ℕ × ℕ × List ℕ",
    regrouped="List Claim",
    shapes=SHAPES,
    part="Part",
    certs="List Cert × List ℕ",
    given="Given",
    kinds="List (ℕ × MatKind)",
    move="Move",
    rule="Rule",
    unlap="ℕ × " * 12 + "List Lain × List (Lap × ℕ) × Var × Var × Var × Var × ℕ",
    book="ℕ × ℕ × List Props",
    items="List Item",
    answers="List (ℕ × ℕ × ℕ)",
    solve="Solve",
    pin="List Var × List Term × List Step × Claim × List Step",
    mask="List Var × List Term",
    hopes="List Hope",
    cue="Cue",
)


def parted(text, sign):
    """The text, cut at this sign outside brackets."""
    parts, depth = [""], 0
    for x in text:
        depth += (x == "(") - (x == ")")
        if x == sign and not depth:
            parts.append("")
        else:
            parts[-1] += x
    return parts


def fields(text):
    """The types in "(a b : T) (c : U := 0)"."""
    groups = (x.strip()[1:].split(" : ", 1) for x in parted(text, ")")[:-1])
    return [kind.split(" := ")[0] for names, kind in groups for _ in names.split()]


def defined(folder):
    found = {}
    for file, names in TYPES.items():
        source = re.sub(r"(?s)/--.*?-/", "", (folder / f"{file}.lean").read_text(encoding="utf-8"))
        for name in names.split():
            kind, body = re.search(rf"(?ms)^(structure|inductive|abbrev) {name}\b(.*?)(?=^\S)", source).groups()
            if kind == "abbrev":
                found[name] = "seq", body.partition(":=")[2]
            elif kind == "structure":
                lines = filter(None, map(str.strip, body.split("\n")[1:]))
                found[name] = "seq", *fields(" ".join(x if x[0] == "(" else f"({x})" for x in lines))
            else:
                cases = (x.split(None, 1) + [""] for x in parted(body, "|")[1:])
                found[name] = "sum", {x[0]: fields(x[1])[: 3 if x[0] == "foldAt" else None] for x in cases}
    return found


def grammar(folder):
    """A row for each type, which names others by their number."""
    known, numbers, rows = defined(folder), {}, []

    def listed(parts):
        return " ".join(map(str, [len(parts), *(x if isinstance(x, int) else number(x) for x in parts)]))

    def number(text):
        text = text.strip()
        if text[0] == "(" and len(parted(text, ")")) == 2 and text[-1] == ")":
            return number(text[1:-1])
        if text not in numbers:
            numbers[text] = n = len(rows)
            rows.append(None)
            head, _, rest = text.partition(" ")
            if len(parts := parted(text, "×")) > 1:
                kind = "seq"
            elif text in ("ℕ", "ℤ", "Bool", "UInt8"):
                kind, parts = "num", []
            elif rest:
                kind, parts = dict(List="list", Array="list", Option="opt")[head], [rest]
            elif text in SHARED:
                kind, parts = "shared", [SHARED.index(text), f"{text}!"]
            else:
                kind, *parts = OWN.get(text) or known[text.rstrip("!")]
            cases = parts.pop().items() if kind == "sum" else ()
            rows[n] = f"{kind} {listed(parts)}\n" + "".join(f"case {x} {listed(of)}\n" for x, of in cases)
        return numbers[text]

    tops = [f"top {name} {number(text)}\n" for name, text in TOPS.items()]
    return "".join(rows + tops)
