# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Takes each prime's arithmetic out of the thin program, as a routine that neighbouring ticks of one kind share (spec/MACHINE.md, section 15)."""

import json
import subprocess
from collections import defaultdict
from itertools import groupby
from math import gcd
from pathlib import Path

from plan.size import messages

ARITHMETIC = "sum", "eq", "spread", "at", "spell", "sumcheck"  # if late
ANY_PRIME = "const", "zero", "copy", "index"
UNNAMED = "op", "who", "tag", "data"


def with_picks(routine, calls):
    """Where ticks add a sum at different offsets, as for a layer's row of some table, a one-hot input picks the offset."""
    for i, x in ((i, routine[i]) for i in calls[0][0]):
        least = x["out"]["o"] = min(own := [offsets[i] for offsets, _ in calls])
        if step := gcd(*(o - least for o in own)):
            x["in"] = [view | {"s": [0, *view["s"]]} for view in x["in"]] + [
                {"b": "@picks", "o": len(calls[0][1]["picks"]), "s": [1] + [0] * len(x["dims"])}
            ]
            x["dims"], x["out"]["s"] = [len(places := range(least, max(own) + 1, step)), *x["dims"]], [
                step,
                *x["out"]["s"],
            ]
            for offsets, call in calls:
                call["picks"] += [int(o == offsets[i]) for o in places]
    if n := len(calls[0][1]["picks"]):
        yield {"op": "buf", "name": "@picks", "kind": "field", "n": n, "each": False}
        yield {"op": "feed", "who": "v", "tag": "", "in": {"b": "@picks"}, "n": n}
    yield from routine


class Routines:
    def __init__(self, lines, buffers, cards):
        self.lines, self.buffers, self.cards = lines, buffers, cards
        self.writers, self.kinds, self.replaced, self.added = defaultdict(list), [], {}, defaultdict(list)
        for i, x in enumerate(lines):
            for b in x["~w"]:
                self.writers[b].append(i)
        primes, returning = [i for i, x in enumerate(lines) if x["op"] == "prime"], set()
        for start, end in reversed([*zip(primes, [*primes[1:], len(lines)])]):
            [test] = [
                i
                for i in range(start, end)
                if lines[i]["op"] == "check" and "prime" in lines[self.writers[lines[i]["in"]["b"]][-1]]
            ]
            carried = sorted((b for b in returning if self.writers[b][0] > start), key=self.writers.get)
            inputs = self.cut(start, test, [lines[test]["in"]["b"], *carried])
            returning = {
                b
                for b in returning.union(inputs)
                if self.writers[b][0] < start and "prime" in lines[self.writers[b][-1]]
            }

    def thin(self):
        return [y for i, x in enumerate(self.lines) for y in (self.replaced.get(i, x), *self.added.get(i, ()))]

    def is_constant(self, b, *but):
        return all(
            self.lines[i]["op"] in ("const", "index", *but)
            and all(self.is_constant(c, *but) for c in self.lines[i]["~r"])
            for i in self.writers[b]
        )

    def one_hots(self, b):
        """Of a list of spans. The thin program makes them once."""
        assert self.is_constant(b, "layout"), f"a late tape reads {b}"
        hot, unit, n, m = (
            b + " hot",
            b + " unit",
            self.buffers[b]["n"],
            next(x["spans"] for x in self.lines if x["op"] == "layout"),
        )
        if hot not in self.buffers:
            self.buffers[hot], self.writers[hot], self.spans = (
                self.buffers[b] | {"name": hot, "kind": "field", "n": m * n},
                self.writers[b],
                m,
            )
            self.buffers[unit] = self.buffers[hot] | {"name": unit, "n": m * m, "each": False}
            self.added[self.writers[b][-1]] += [
                {
                    "op": "const",
                    "who": "v",
                    "tag": "",
                    "out": unit,
                    "data": [int(i % (m + 1) == 0) for i in range(m * m)],
                    "~r": [],
                    "~w": [unit],
                },
                {
                    "op": "copy",
                    "who": "v",
                    "tag": "",
                    "dims": [m, n],
                    "out": {"b": hot, "s": [n, 1]},
                    "in": {"b": unit, "s": [1, 0], "l": {"b": b, "s": [0, 1]}, "ls": m},
                    "~r": [unit, b],
                    "~w": [hot],
                },
            ]
        return hot

    def unlisted(self, x):
        """A sum with one more dim and those one-hots, for a view that has their list."""

        def wider(view):
            if view is listed:
                return {key: view[key] for key in view if key not in ("l", "ls")} | {"s": [view["ls"], *view["s"]]}
            return view | {"s": [0, *view["s"]]} | ({"l": wider(view["l"])} if "l" in view else {})

        views = [x["out"], *x["in"]] if x["op"] == "sum" else []
        for listed in views + [view["l"] for view in views if "l" in view]:
            if (spans := listed.get("l")) and not self.is_constant(spans["b"]):
                hot = spans | {"b": self.one_hots(spans["b"]), "s": [self.buffers[spans["b"]]["n"], *spans["s"]]}
                return self.unlisted(
                    x | {"dims": [self.spans, *x["dims"]], "out": wider(x["out"]), "in": [*map(wider, x["in"]), hot]}
                )
        return x

    def cut(self, start, test, outputs):
        """Returns the buffers that the routine is fed."""

        def is_own(i):
            return (
                i > start
                and not lines[i].get("clear")
                and lines[i]["op"] in (ARITHMETIC if "prime" in lines[i] else ANY_PRIME)
            )

        lines = self.lines
        rounds = [i for i in range(start, test) if lines[i]["op"] == "sumcheck" and "prime" in lines[i]]
        own, inputs, seen, wanted = set(), [], set(), [*outputs, *(lines[i]["r"]["b"] for i in rounds)]
        for b in (b for b in wanted if b not in seen):
            seen.add(b)
            if all(map(is_own, self.writers[b])) and not self.is_constant(b):
                own.update(self.writers[b])
                wanted += [c for i in self.writers[b] for c in lines[i]["~r"]]
            elif not self.is_constant(b):
                inputs.append(b if self.buffers[b]["kind"] == "field" else self.one_hots(b))
        routine = self.canonical(
            [
                *({"op": "feed", "in": {"b": b}, "n": self.buffers[b]["n"]} for b in inputs),
                *(self.unlisted(lines[i]) for i in sorted(own)),
                {"op": "latetape", "outs": outputs},
            ]
        )
        short = {x["name"] for x in routine if x["op"] == "buf" and x["n"] <= 2**14}
        offsets = {
            i: x["out"].pop("o", 0)
            for i, x in enumerate(routine)
            if x["op"] == "sum" and x["add"] and x["out"]["b"] in short and '"l":' not in json.dumps(x)
        }
        self.replaced[test] = {
            "op": "latetape",
            "who": "v",
            "tag": lines[test]["tag"],
            "in": inputs,
            "picks": [],
            "outs": outputs,
            "~r": inputs,
            "~w": outputs,
        }
        if [text := json.dumps([x | {"tag": ""} for x in routine])] != [kind[0] for kind in self.kinds[:1]]:
            self.kinds.insert(0, (text, routine, []))
        self.kinds[0][2].insert(0, (offsets, self.replaced[test]))
        for i, x in ((i, lines[i]) for i in rounds):
            turns = [
                [len([*run]), *turn]
                for turn, run in groupby(
                    (n, n if k > x["rounds"] else 1) for k, n in enumerate(messages(x, self.buffers, self.cards))
                )
            ]
            self.replaced[i] = {"op": "lateturns", "who": "v", "turns": turns, "~r": [], "~w": [x["r"]["b"]]} | {
                key: x[key] for key in ("tag", "work", "rounds", "r")
            }
            if any("~now" in y and x["coef"]["b"] in y["~r"] for y in lines[i:test]):
                self.with_coins(i, turns[-1][1])
        lines[test]["~source"] = True
        for i in own:
            lines[i]["~w"] = [b if b not in outputs else self.alias(b) for b in lines[i]["~w"]]
        return inputs

    def with_coins(self, i, n):
        """If all its operands are masked, their weights are the challenges behind the rounds'."""
        x, heard = self.lines[i], self.lines[i]["r"]["b"] + " heard"
        assert n == sum(v.get("secret", False) for s in x["summands"] for v in s["in"]), "a weight isn't a coin"
        self.buffers[heard] = self.buffers[x["r"]["b"]] | {"name": heard, "n": x["rounds"] + n}
        self.replaced[i] |= {"rounds": x["rounds"] + n, "r": {"b": heard}, "~w": [heard]}
        self.added[i] += [
            {"op": "copy", "who": "v", "tag": x["tag"], "dims": [size], "out": out | {"s": [1]}}
            | {"in": {"b": heard, "o": first, "s": [1]}, "~r": [heard], "~w": [out["b"]], "~now": True}
            for out, first, size in ((x["r"], 0, x["rounds"]), (x["coef"], x["rounds"], n))
        ]

    def alias(self, b):
        """So that the thin program takes an output from the tape, and not from the lines."""
        self.buffers[b + "'"] = self.buffers[b]
        return b + "'"

    def canonical(self, lines):
        """With the constants that they read, and buffers numbered as they come."""

        def named(v, key=None):
            if isinstance(v, dict):
                return {k: named(w, k) for k, w in v.items() if k[0] != "~"}
            if key in UNNAMED or not isinstance(v, list) and v not in self.buffers:
                return v
            if isinstance(v, list):
                return [*map(named, v)]
            if v not in names:
                names[v] = f"@{len(names)}"
                out.append(
                    {key: y for key, y in self.buffers[v].items() if key in ("op", "kind", "n", "each", "digits")}
                    | {"name": names[v]}
                )
                for i in self.writers[v] if self.is_constant(v) else ():
                    add(self.lines[i])
            return names[v]

        def add(x):
            if x["op"] == "spell":  # An input is reduced as it is fed.
                assert [*map(int, self.lines[self.writers[x["w"]["b"]][0]]["data"])] == [1, 2**64] and not x["signed"]
                x = {
                    "op": "copy",
                    "tag": x["tag"],
                    "dims": [x["n"]],
                    "in": x["in"] | {"s": [1]},
                    "out": x["out"] | {"s": [1]},
                }
            out.append({"tag": ""} | named(x) | {"who": "v"})
            out[-1].pop("clear", None)

        names, out = {}, []
        for x in lines:
            add(x)
        return out

    def compiled(self, path, header):
        picks = {key: x for key, x in header.get("tape", {}).items() if key == "picks"}
        with open(f"{path}.routines", "w") as file:
            print(
                json.dumps(
                    {key: x for key, x in header.items() if key not in ("tape", "pools")}
                    | {"routines": len(self.kinds)}
                    | picks
                ),
                file=file,
            )
            for kind, (_, routine, calls) in enumerate(self.kinds):
                calls[0][1]["next"] = True
                file.writelines(
                    json.dumps({"op": x["op"]} | x, separators=(",", ":")).replace('"@', f'"{kind}:') + "\n"
                    for x in with_picks(routine, calls)
                )
        done = subprocess.run(
            [
                Path(__file__).parent.parent / "verifier/target/release/verifier",
                file.name,
                "--tape",
                f"{path}.thin.late",
            ]
        )
        assert done.returncode == 6, "a routine has no tape"
        return Path(f"{path}.thin.late").read_bytes()
