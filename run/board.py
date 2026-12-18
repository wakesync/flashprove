# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The board has a line for each turn, which names the line before it.

A line has the turn's batches, the count of those withheld, and two roots: over the asks whose lines were taken, and over the lines dropped.
A client gets paths to its own leaves (out/marks). All paths are equally long, so they don't show the count. No one else's drops show.
"""

import json
import os
import re
from pathlib import Path
from collections import defaultdict

from own import No, handed
from run.seeds import H

DEPTH, FIRST, HEX = 24, "0" * 64, re.compile("[0-9a-f]{64}").fullmatch
FILE = re.compile(r"\w[\w.-]{0,63}(/\w[\w.-]{0,63}){0,6}", re.A).fullmatch


def hashed(*things):
    return H(9, json.dumps(things).encode()).hex()


RENEWAL = 7200  # seconds, for bf16 with all rooms' trials
count = lambda line: len(line["batches"]) + line["withheld"]


def ticket(ask):
    return H(9, b"ticket" + ask).hex()


def head(text):
    return H(9, b"line" + text).hex()


def parsed(text):
    """None for all but JSON that has each name once."""

    def once(pairs):
        if len(found := dict(pairs)) < len(pairs):
            raise ValueError
        return found

    try:
        return json.loads(text, object_pairs_hook=once, parse_constant=int)
    except (ValueError, RecursionError):
        return None


def guarded(folder):
    """The models that read the texts under the keys whose record lies here."""
    record, par = (handed(folder, f"record/{x}") or b"" for x in ("record.json", "par"))
    guard = (parsed(record) or {}).get("safeguard") or {}
    return {*["classifier"] * bool(guard.get("classifier")), *["judge"] * (b"judge_key" in par)}


def unguarded(found):
    """For sites in their order, with what guards each: what a later one lacks."""
    return [f"Site {k + 1} lacks the {' and '.join(sorted(x))} of a site ahead, and a padded text gets there." for k in range(len(found)) if (x := set().union(*found[:k]) - found[k])]


def waits(answer):
    return type(answer) is not dict or not answer or bool(answer.get("pending"))


def lay(path, content, new=False, group=False):
    """Whole or not at all."""
    path.parent.mkdir(mode=0o700 + 0o70 * group, parents=True, exist_ok=True)
    with open(
        part := path.with_name(f".{os.urandom(8).hex()}"), "xb", opener=lambda *x: os.open(*x, 0o600 + 0o40 * group)
    ) as file:
        file.write(content)
        file.flush()
        os.fsync(file)
    try:
        (os.link if new else os.replace)(part, path)
    finally:
        part.unlink(missing_ok=True)


def tree(seed, leaves):
    """The root and each leaf's path. The seed draws the places, and fills the empty ones."""
    level, at, paths = {}, -1, {leaf: [] for leaf in leaves}
    for place, leaf in sorted((int(hashed("place", seed, leaf), 16) % 2 ** (DEPTH - 1), leaf) for leaf in paths):
        level[at := max(place, at + 1)] = leaf, [leaf]
    for depth in range(DEPTH):
        above = {}
        for at in {at // 2 for at in level}:
            (a, left), (b, right) = (
                level.get(i) or (hashed("empty", seed, depth, i), []) for i in (2 * at, 2 * at + 1)
            )
            for under, beside in (left, b), (right, a):
                for leaf in under:
                    paths[leaf].append(beside)
            above[at] = hashed("node", *sorted((a, b))), left + right
        level = above
    return level[0][0] if level else hashed("empty", seed), paths


def post(out, tick, pace, batches, withheld, taken, dropped):
    """Ends a turn, and returns its number. taken has (ask, line) and dropped (ask, line, why), counted from 0."""
    with open(out / "board", "ab+") as file:
        file.seek(start := max(file.tell() - 2**21, 0))
        whole = file.read().rpartition(b"\n")[0]
        file.truncate(start + len(whole) + bool(whole))
        turn = json.loads(last)["turn"] + 1 if (last := whole.rpartition(b"\n")[2]) else 0
        fresh, numbers, marks, line = lambda: os.urandom(32).hex(), defaultdict(list), defaultdict(list), {}
        tickets = {name: ticket(handed(out.parent / "in", name) or b"") for name in {x[0] for x in (*taken, *dropped)}}
        for name, i in taken:
            numbers[name].append(i)
        for kind, own in ("taken", [(name, sorted(x), "") for name, x in numbers.items()]), (
            "dropped",
            [(name, [i], why) for name, i, why in dropped],
        ):
            own = [
                (name, {"turn": turn, "kind": kind, "lines": x, "why": why, "salt": fresh()}) for name, x, why in own
            ]
            leaves = [(tag(tickets[name], mark), mark["why"]) for name, mark in own]
            line[kind], paths = tree(fresh(), [hashed("leaf", *x) for x in leaves])
            for (name, mark), x in zip(own, leaves):
                marks[name].append(json.dumps(mark | {"path": paths[hashed("leaf", *x)]}) + "\n")
        for name, own in marks.items():
            lay(
                path := out / "marks" / name,
                (path.read_bytes() if path.exists() else b"") + "".join(own).encode(),
                group=True,
            )
        line = {
            "turn": turn,
            "before": head(last) if last else FIRST,
            "tick": int(tick),
            "pace": int(pace),
            "batches": sorted(batches),
            "withheld": withheld,
        } | line
        file.write(json.dumps(line).encode() + b"\n")
        file.flush()
        os.fsync(file)
    return turn


def tag(of, mark):
    return hashed("tag", mark["salt"], of, mark["lines"])


def read(text):
    """The lines, each with its head."""
    lines, named = [], set()
    for turn, words in enumerate(text.splitlines()):
        match line := parsed(words):
            case {
                "turn": int(number),
                "before": before,
                "tick": int(tick),
                "pace": int(pace),
                "batches": [*names],
                "withheld": int(withheld),
                "taken": str(),
                "dropped": str(),
            } if (
                number == turn
                and before == (lines[-1]["head"] if lines else FIRST)
                and 0 <= min(numbers := (tick, pace, withheld)) <= max(numbers) < 2**40
                and all(type(x) is str and HEX(x) and x not in named and not named.add(x) for x in names)
            ):
                lines.append(line | {"head": head(words)})
            case _:
                raise No(
                    f"the board's line {turn} is malformed, repeats a batch or doesn't follow the lines read before"
                )
    return lines


def skips(old, new):
    """Whether whole ticks are left out, as for a renewal."""
    pace, gap = new["pace"], new["tick"] - old["tick"]
    return old["pace"] == pace > 0 and count(old) == count(new) and not gap % pace and pace < gap <= pace + RENEWAL


def uneven(lines, since, now):
    for old, new in zip(lines[max(since - 1, 0) :], lines[max(since, 1) :]):
        if not skips(old, new) and (
            old["pace"] != new["pace"]
            or new["pace"]
            and (count(old), old["tick"] + old["pace"]) != (count(new), new["tick"])
        ):
            yield f"turn {new['turn']} changes the count of batches, or is off the pace"
    if (
        lines
        and lines[-1]["pace"]
        and not -RENEWAL <= lines[-1]["tick"] - now + (slack := 2 * lines[-1]["pace"]) <= 2 * slack
    ):
        yield f"the newest line is far from this clock, by {abs(now - lines[-1]['tick']) // 3600:.0f} hours or more"


def logged(text):
    """The batches in a site's log, or in a copy of its board."""
    return {*re.findall("[0-9a-f]{64}", "\n".join(re.findall(r'^[0-9a-f]{64}$|"batches": \[.*?\]', text, re.M)))}


def noted(path, name):
    with open(path, "a") as file:
        file.write(f"\n{name}\n")
        file.flush()
        os.fsync(file)


def joined(sites, stop):
    """A further site shows in the logs of those ahead, so an image from before it doesn't fit them."""
    logs = {x: Path((x / "logs").read_text()) for x in sites if (x / "logs").exists()}
    [stop(f"{log}, the log of {x.parent}, is gone or has other names.") for x, log in logs.items() if unlogged(x, log, False) is None]
    for private, log in logs.items():
        name, judge = os.urandom(32).hex(), [*private.glob("judge/private")]
        [noted(log, x) for x in unlogged(private, log) or ()]
        [noted(x, name) for x in (*(x / "released" for x in (*judge, private)), log)]


def unlogged(private, log, all=True):
    """The site's last name if the log lacks just that, as after a stop between both notes, and None if it doesn't fit."""
    there = logged(log.read_text(errors="replace")) if log.is_file() else {""}  # first, since a site notes a name ahead of its log
    names = [*filter(HEX, own.read_text(errors="replace").split())] if (own := private / "released").exists() else []
    last = names[-9:] * all
    return None if there - {*names} or {*last[:-1]} - there else [*{*last} - there]


def marked(lines, of, text):
    """The ask's lines under each kind of root, and the marks that show it. Others count as none."""
    found, good = {"taken": set(), "dropped": set()}, b""
    for words in text.splitlines():
        match mark := parsed(words):
            case {
                "turn": int(turn),
                "kind": "taken" | "dropped" as kind,
                "lines": [*own],
                "why": str(why),
                "salt": str(),
                "path": [*path],
            } if (
                0 <= turn < len(lines)
                and len(path) == DEPTH
                and {*map(type, path)} == {str}
                and {*map(type, own)} == {int}
                and (kind == "taken" or len(own) == 1)
            ):
                node = hashed("leaf", tag(of, mark), why)
                for beside in path:
                    node = hashed("node", *sorted((node, beside)))
                if node == lines[turn][kind] and {*own} - found[kind]:
                    found[kind].update(own)
                    good += words + b"\n"
    return *found.values(), good
