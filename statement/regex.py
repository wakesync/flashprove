# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Regular expressions over bytes (spec/semantics/constraints.md). It follows Lean's reader.

A tree is ("empty",), ("symbols", ranges), ("anchor", condition), ("sequence" or "choice", first, second) or ("repeated", body, least, most).
"""

import string
import sys

sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
DIGITS, EMPTY = string.digits, ("empty",)
NAME = frozenset(DIGITS + string.ascii_letters + "_")


def symbols(ranges):
    return "symbols", tuple(ranges)


def nested(name, empty, parts):
    found = parts[-1] if parts else empty
    for part in reversed(parts[:-1]):
        found = name, part, found
    return found


def ranges_of(member):
    found = []
    for s in range(256):
        if member(s):
            if found and found[-1][1] == s - 1:
                found[-1][1] = s
            else:
                found.append([s, s])
    return [tuple(r) for r in found]


def other_case(s):
    return s + 32 if 65 <= s <= 90 else s - 32 if 97 <= s <= 122 else s


CLASSES = {
    "d": [(48, 57)],
    "D": [(0, 47), (58, 255)],
    "s": [(9, 13), (32, 32)],
    "S": [(0, 8), (14, 31), (33, 255)],
    "w": [(48, 57), (65, 90), (95, 95), (97, 122)],
    "W": [(0, 47), (58, 64), (91, 94), (96, 96), (123, 255)],
}
CONTROLS = dict(zip("afnrtv", (7, 12, 10, 13, 9, 11)))
ANCHORS = (
    ("^", "piece_start"),
    ("$", "text_end"),
    ("\\A", "text_start"),
    ("\\Z", "text_end"),
    ("\\B", "not_word_boundary"),
    ("\\b{start}", "word_start"),
    ("\\b{end}", "word_end"),
    ("\\b", "word_boundary"),
)


class NoRegex(Exception):
    pass


def parse(source):
    """The expression as a tree, or None."""
    flags = next((f for f in ("(?is)", "(?si)", "(?i)", "(?s)") if source.startswith(f)), "")
    s, any_case, dot_all = source[len(flags) :], "i" in flags, "s" in flags

    def need(condition):
        if not condition:
            raise NoRegex

    def byte(b):
        return symbols(sorted({(b, b), (other_case(b), other_case(b))}) if any_case else [(b, b)])

    def character(c):
        need(ord(c) < 128 or not any_case)
        return (
            byte(ord(c)) if ord(c) < 128 else nested("sequence", None, [symbols([(b, b)]) for b in c.encode("utf-8")])
        )

    def escaped(i):  # a byte, a list of ranges or a character
        need(i < len(s))
        c = s[i]
        if c in CLASSES or c in CONTROLS:
            return CLASSES.get(c) or CONTROLS[c], i + 1
        if c == "x" and i + 2 < len(s):
            need(all(h in DIGITS + "abcdefABCDEF" for h in s[i + 1 : i + 3]))
            return int(s[i + 1 : i + 3], 16), i + 3
        need(c not in NAME or c == "_")
        return c, i + 1

    def member(i):
        need(i < len(s) and s[i : i + 2] != "[:")
        value, i = escaped(i + 1) if s[i] == "\\" else (s[i], i + 1)
        need(not isinstance(value, str) or ord(value) < 128)
        return (ord(value) if isinstance(value, str) else value), i

    def character_class(i):
        outside = s[i : i + 1] == "^"
        i, found, first = i + outside, [], True
        while first or s[i : i + 1] != "]":
            low, i = member(i)
            if s[i : i + 1] == "-" and s[i + 1 : i + 2] not in ("", "]"):
                high, i = member(i + 1)
                need(isinstance(low, int) and isinstance(high, int) and low <= high)
                found.append((low, high))
            else:
                found += [(low, low)] if isinstance(low, int) else low
            first = False
        inside = lambda b: any(low <= b <= high for low, high in found)
        return symbols(ranges_of(lambda b: (inside(b) or any_case and inside(other_case(b))) != outside)), i + 1

    def repeats(i):
        return i < len(s) and s[i] in "*+?{"

    def digits(i):
        j = i
        while j < len(s) and s[j] in DIGITS:
            j += 1
        return s[i:j], j

    def repetition(found, i):
        if not repeats(i):
            return found, i
        if s[i] != "{":
            (least, most), i = {"*": (0, None), "+": (1, None), "?": (0, 1)}[s[i]], i + 1
        else:
            low, i = digits(i + 1)
            high, i = digits(i + 1) if s[i : i + 1] == "," else (low, i)
            need(s[i : i + 1] == "}" and (low or high) and len(low + high) < 4000)
            least, most, i = int(low or "0"), int(high) if high else None, i + 1
            need(most is None or least <= most)
        i += s[i : i + 1] == "?"
        need(not repeats(i))
        return ("repeated", found, least, most), i

    close = lambda group: nested("choice", None, group[0] + [nested("sequence", EMPTY, group[1])])
    group, outer, i = ([], []), [], 0
    try:
        while i < len(s):
            c = s[i]
            if c == "|":
                group, i = (group[0] + [nested("sequence", EMPTY, group[1])], []), i + 1
                continue
            if c == "(":
                need(s[i + 1 : i + 2] != "?" or s[i + 2 : i + 3] == ":")
                outer.append(group)
                group, i = ([], []), i + (3 if s[i + 1 : i + 2] == "?" else 1)
                continue
            place = next((a for a in ANCHORS if s.startswith(a[0], i)), None)
            if c == ")":
                need(outer)
                found, group, i = close(group), outer.pop(), i + 1
            elif place:
                found, i = ("anchor", place[1]), i + len(place[0])
                need(not repeats(i))
            elif c == "[":
                found, i = character_class(i + 1)
            elif c == ".":
                found, i = symbols([(0, 255)] if dot_all else [(0, 9), (11, 255)]), i + 1
            elif s[i : i + 2] == "\\m":
                found, i = symbols([(256, 256)]), i + 2
            elif c == "\\":
                value, i = escaped(i + 1)
                found = (
                    character(value)
                    if isinstance(value, str)
                    else byte(value) if isinstance(value, int) else symbols(value)
                )
            else:
                need(not repeats(i))
                found, i = character(c), i + 1
            found, i = repetition(found, i)
            group[1].append(found)
        need(not outer)
    except NoRegex:
        return None
    return close(group)


def spelled(x, level=0):
    """The one spelling that specs take."""
    grouped = lambda needed, s: f"(?:{s})" if needed else s
    match x:
        case "symbols", own:
            inside = lambda b: any(low <= b <= high for low, high in own)
            one = lambda b: chr(b) if chr(b) in NAME or b == 32 else "\\x%02x" % b
            ranges = ranges_of(inside)
            listed = "".join(one(a) if a == b else one(a) + "-" + one(b) for a, b in ranges)
            lone = len(ranges) == 1 and ranges[0][0] == ranges[0][1]
            found = "." if ranges == [(0, 9), (11, 255)] else listed if lone else f"[{listed or r'^\x00-\xff'}]"
            return found if not inside(256) else f"(?:{found}|\\m)" if ranges else "\\m"
        case "anchor", own:
            return grouped(level > 2, next(a for a, condition in ANCHORS if condition == own))
        case "sequence", first, second:
            return grouped(level > 1, spelled(first, 2) + spelled(second, 1))
        case "choice", first, second:
            return grouped(level > 0, spelled(first, 1) + "|" + spelled(second, 0))
        case "repeated", body, least, most:
            counts = f"{{{least},}}" if most is None else f"{{{least}}}" if least == most else f"{{{least},{most}}}"
            return grouped(level > 2, spelled(body, 3) + {(0, None): "*", (1, None): "+", (0, 1): "?"}.get((least, most), counts))
    return grouped(level > 0, "")
