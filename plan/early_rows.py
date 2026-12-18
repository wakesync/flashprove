# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Starts a table's row values as soon as their weights exist, so that they fill the waits of a tick's later sum-checks. See
spec/MACHINE.md, section 2, "aside"."""

from collections import Counter, defaultdict
from copy import copy
from itertools import groupby

GRAM_TRACK, INDEX_TRACK = 1, 2
LONG_TRACK = INDEX_TRACK
MOVABLE = "const", "words", "eq", "sum", "copy"  # The lines that make the weights come along if they are these.


def changed(line, fields, reads=(), writes=(), op=None):
    line = copy(line)
    line.op, line.fields, line.reads, line.writes = op or line.op, fields, {"p": list(reads), "v": []}, list(writes)
    return line


def start_sooner(lines, chosen, long=2**63):
    """Each claim of the chosen lines goes behind the earliest sum-check that it can, but for the first (a ring counts as one) and the last.
    A read has time for two sets of columns, so psi goes with the first claim, and no claim goes alone. A small table is read once.
    The read of a table of 'long' words has a track to itself, and only root C waits for it."""
    count, named = Counter(b for line in lines for b in line.writes), {}
    makers, ready = {}, {}  # by buffer: its one line, if that may move, and the first line after which it can exist
    moved, grams, sumchecks, along, longs, joins = {}, defaultdict(list), [], set(), defaultdict(list), set()

    def bring(b, place):
        if b in makers and place < moved.get(i := makers[b], i):
            moved[i] = place
            for x in lines[i].reads["p"]:
                bring(x, place)

    def share_out(i, line):
        def place_for(*weights):
            late = any(
                "prime" in lines[k].fields for k in sumchecks
            )  # Late sum-checks leave spare time from the first on.
            return next(
                (k for k in sumchecks[not late : -1] if all(k >= ready[b] for b in (planes, *psi, *weights))), i
            )

        (planes, *psi), (L, *z) = line.reads["p"][: 2 + ("mix" in line.fields)], line.writes[:2]
        after = lines[i + 1]  # It reads L.
        claims = defaultdict(list, {place_for(): []})
        for claim in line.fields["claims"]:
            claims[place_for(named[claim["wa"]["b"]], named[claim["wl"]["b"]])].append(claim)
        fields, own, left, leading = line.fields, [], len(line.fields["claims"]), True
        for place in sorted(claims):
            own, left, first = own + claims[place], left - len(claims[place]), leading
            if left and (1 in (left, first + len(own)) or planes.n < 2**24):
                continue
            weights = [named[claim[key]["b"]] for claim in own for key in ("wa", "wl")]
            grams[place].append(
                changed(line, fields | {"claims": own}, [planes] + psi * first + weights, [L] * first + z)
            )
            if planes.n >= long and first and not left and place < i:
                longs[place] += [grams[place].pop(), after]
                along.add(after)
                joins.add(next(k for k in range(i, len(lines)) if lines[k].op == "join"))
            elif first and "prime" in lines[place].fields and after.op in ("bitsum", "raise"):
                grams[place].append(after)
                along.add(after)
            own, leading = [], False  # Longs and prime's bitsum go with the first part only.
            fields = {key: x for key, x in fields.items() if key not in ("psi", "L", "period", "mix")}
            for b in weights:
                bring(b, place)

    for i, line in enumerate(lines):
        sumchecks = (
            []
            if line.op == "sums"
            else sumchecks + [i] * (line.op == "sumcheck" or line.op == "ring" and not sumchecks)
        )
        if line in chosen:
            share_out(i, line)
        for b in line.writes:
            named[b.name], ready[b] = b, i
            if line.op in MOVABLE and count[b] == 1 and b.n < 2**20:
                makers[b], ready[b] = i, max((ready.get(x, i) for x in line.reads["p"]), default=0)

    weights, out = defaultdict(list), []
    for i in sorted(moved):
        weights[moved[i]].append(lines[i])
    for i, line in enumerate(lines):
        if line in chosen:
            out += grams[i]
        elif i in grams:
            out += [line, *weights[i]]
            for track, reads in (GRAM_TRACK, grams[i]), (LONG_TRACK, longs[i]):
                if reads:
                    start, end = (changed(reads[0], {"track": track}, op="aside") for track in (track, 0))
                    out += [start, *reads, end]
        elif i not in moved and line not in along:
            out += [line] + [changed(line, {"track": LONG_TRACK})] * (i in joins)
    return lay_sooner(out)


def lay_sooner(lines):
    """The index's planes need no coins, so they are laid beside what follows the last tick."""
    out, place = [], None
    for own, run in groupby(
        lines, lambda line: line.op in ("matrix", "planes") and line.who == "p" and not line.fields.get("late")
    ):
        if own and place and (run := [*run])[-1].op == "planes":
            start, end, join = (
                changed(run[0], {"track": track}, op=op)
                for op, track in (("aside", INDEX_TRACK), ("aside", 0), ("join", INDEX_TRACK))
            )
            out[place:], run = [start, *run, end, *out[place:]], [join]
        for line in run:
            out.append(line)
            place = len(out) if line.op == "lanes" else place
    return out


def fetch_sooner(lines):
    """Once a tick has folded its bf16 weights, the next large upload starts, if it needs no more room than they leave."""
    out, room = [], 0
    for line in lines:
        if (
            room
            and line.op == "call"
            and line.fields["name"] == "fetch"
            and not line.fields.get("late")
            and room / 4 < line.writes[0].n <= room
        ):
            out.insert(place, line)
            room = 0
            continue
        out.append(line)
        if line.op == "early" and "rest" in line.fields:
            place, room = len(out), room + sum(part["rows"] * part["len"] for part in line.fields["parts"])
        elif line.op == "sums":
            room = 0
    return out
