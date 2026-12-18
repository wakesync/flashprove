# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit of a model's program in a class (spec/HIDING.md, section 6)."""

from collections import defaultdict
from functools import cache, reduce
from math import ceil, inf, prod

import numpy as np

from plan.audit.advice import AdviceAudit
from plan.audit.common import SMALL, Mark, factors, heard, kept, named, need, plain, small


class PagedAudit(AdviceAudit):
    """A model's program of a class (HIDING.md, section 6). A region stands for its pieces. Blank pages are 0, so an honest yes shows
    nothing of their weights."""

    def __init__(self, *args):
        self.held, self.cut_from = {}, {}  # copied coins -> their source, and the bytes that they span there
        self.region_of, self.regions = {}, []  # of pieces; of the latest tick
        self.pieces, self.named = (
            {},
            {},
        )  # where the prover reads one -> its region and name; the function's name -> that
        self.laid_at, self.own = {}, defaultdict(list)  # of hashed pieces and padded arrays; row values by page
        super().__init__(*args)

    def whole(self, line):
        """With regions in place of pieces."""
        regions, tables, block = self.regions, [], line["block"]
        for t in line["tables"]:
            r = next(
                (
                    r
                    for r in regions
                    if r["first"] <= t["first"] < r["first"] + r["pages"] * ceil(r["A"] / block) * block
                ),
                None,
            )
            if not r:
                tables.append(t)
                continue
            page, rest = divmod(t["first"] - r["first"], ceil(r["A"] / block) * block)
            need(not rest and t["A"] == r["A"] and page + t["J1"] * t["J2"] <= r["pages"], "a piece leaves its pages")
            need(self.region_of.setdefault(t["planes"]["b"], r["name"]) == r["name"], "a piece has two regions")
            need(
                t["planes"]["b"] != r["name"] or t["planes"].get("o", 0) == 256 * page * r["A"],
                "a piece lies on other pages",
            )
            r.setdefault("used", set()).add((page, page + t["J1"] * t["J2"]))
            self.pieces[t["planes"]["b"], t["planes"].get("o", 0)] = r, f"{r['name']}@{page}"
            r["claims"] = [
                c for c in t.get("claims", ()) if any(m.name in self.printed_by for m in self.read(c["wa"], n=2))
            ]
        for r in regions:
            used = sorted(r.get("used", ()))
            need(all(a[1] <= b[0] for a, b in zip(used, used[1:])), "two pieces share a page")
            tables.append(
                dict(
                    planes={"b": r["name"]},
                    J1=r["pages"],
                    A=r["A"],
                    J2=1,
                    R=256,
                    places=r["pages"] * r["A"],
                    first=r["first"],
                    claims=r.get("claims", []),
                )
            )
        return line | {"tables": tables}

    def on_sums(self, line):
        self.regions, self.printed_by = line.get("regions", []), set()
        super().on_sums(self.whole(line) if self.regions else line)
        self.ticks[-1].regions, self.ticks[-1].grams, self.ticks[-1].chunks = (
            self.regions,
            line["tables"][0]["G"]["b"],
            [],
        )
        for r in self.regions:
            z, first, n = r["z"]
            self.claims[z].append((first, first + n, r["name"]))

    def on_bitproduct(self, line):
        self.printed_by.add(line["b"])
        for t in (t for t in line["tables"] if t["planes"] in self.held):
            need(t["J1"] * t["A"] * t["R"] == self.held[t["planes"]], "a fingerprint leaves out some pages")
            t["J1"] = self.buffers[t["planes"]]["n"] // (t["A"] * t["R"])
        super().on_bitproduct(line)

    def on_buf(self, line):
        """A region's last, blank pages may have no memory, and the prover may lay it again."""
        if "whole" in line:
            self.held[line["name"]], line["n"] = line["n"], line["whole"]
        if line["name"].startswith("pages of "):
            self.restored.add(line["name"].rpartition(".")[2])
        super().on_buf(line)

    def on_gram(self, line):
        if (spot := (line["planes"]["b"], line["planes"].get("o", 0))) in self.pieces:
            r, piece = self.pieces[spot]
            common = [
                c for c in line["claims"] if c["z"].get("o", 0) < r["common"] * line["J1"] * line["J2"] * line["R"]
            ]
            super().on_gram(
                {key: x for key, x in line.items() if key not in ("psi", "mix")}
                | {"planes": {"b": piece}, "claims": line["claims"][len(common) :]}
            )
            line = line | {"planes": {"b": r["name"]}, "claims": common}
        super().on_gram(line)
        for r in self.regions[:1]:
            self.ticks[-1].z = r["z"][0]

    def end_chain(self, line, B4, L3):
        super().end_chain(line, B4, L3)
        tick = self.ticks[-1]
        for i, r in enumerate(self.regions):
            tick.left[r["name"]] = Mark("chain", L3["b"], self.time + i / len(self.regions))
            tick.psi[r["name"]], tick.read[r["name"]] = min(tick.psi.values()), max(tick.read.values())
            self.write({tick.left[r["name"]]}, L3, n=inf)

    def on_lanes(self, line):
        for r in self.regions:
            r["at"] = line["tables"][0]["k"]["b"], 2 * r.get("kind", -1)
        super().on_lanes(self.whole(line) if self.regions else line)

    def on_ring(self, line):
        """Polynomials on copied coins are filed under the source, which the verifier weighs."""
        super().on_ring(line)
        need(
            len({self.cut_from.get(x := line[key]["b"], [x])[0] for key in ("b1", "b2", "b3")}) == 3,
            "polynomials are shared",
        )
        if x in self.cut_from and self.rings[x]:
            (name, low, high), out = self.cut_from[x], line["out"]
            first, end = low // 61, ceil(high / 61)
            need(all(b <= first or end <= a for a, b, _ in self.rings[name]), "polynomials are shared")
            self.rings[name].append((first, end, out["b"]))
            self.parts.update(dict.fromkeys(((name, run) for run in range(first, end)), (out["b"], out.get("o", 0))))

    def gathered(self, inputs, out):
        super().gathered([*inputs, *(self.region_of[name] for name in inputs if name in self.region_of)], out)

    def on_sum(self, line):
        out, dims = line["out"], line["dims"]
        if line["op"] == "copy" and line["in"]["b"] in self.tossed:  # the live part of some coins
            at = [sum(s * i for s, i in zip(x["s"], np.indices(dims, sparse=True))).ravel() for x in (line["in"], out)]
            need(
                len(np.unique(at[0])) == len(np.unique(at[1])) == self.buffers[out["b"]]["n"]
                and out["b"] not in self.tossed,
                "coins are repeated",
            )
            self.tossed[out["b"]], self.range[out["b"]] = self.tossed[line["in"]["b"]], self.range[line["in"]["b"]]
            self.cut_from[out["b"]] = line["in"]["b"], *self.span(line["in"], dims)
        if out["b"].startswith("pages of "):
            if out["b"] in self.hashed:
                return need(
                    self.laid_at.get(line["in"]["b"]) == (out["b"], out.get("o", 0)), "a region is laid in two ways"
                )
            self.laid_at[line["in"]["b"]] = out["b"], out.get("o", 0)
        if out["b"].startswith("padded.") and line["op"] == "copy":
            self.laid_at[out["b"]] = line["in"]["b"]
        super().on_sum(line)
        if line["op"] == "copy" and out["b"].startswith("row values.") and self.regions:
            low, high = self.span(line["in"], dims)
            claims = [
                (start - low, end - start, table)
                for start, end, table in self.claims[line["in"]["b"]]
                if low <= start < high
            ]  # Empty ones are missing.
            start, end = self.span(
                out,
                [
                    1 if any(n < high - low for _, n, _ in claims) and s == max(out["s"]) else n
                    for n, s in zip(dims, out["s"])
                ],
            )
            self.own[out["b"]] += [(start + at // n * max(out["s"]), end - start, table) for at, n, table in claims]
            self.readings.pop(out["b"])
        elif line["op"] == "copy" and out["b"].startswith("G and z."):
            self.readings.pop(out["b"], None)
        elif (
            self.ticks
            and self.regions
            and line["op"] == "sum"
            and "v" in line["who"]
            and out["b"].startswith("weights.")
        ):
            marks = [self.read(x, dims) for x in line["in"]]
            if len(marks) == 3 and all(any(m.kind == "chain" for m in own) for own in marks[:2]):
                self.ticks[-1].chunks.append((self.span(line["in"][1], dims), self.span(out, dims), prod(dims)))
            for r in self.regions:
                if (
                    dims == [256]
                    and (out.get("o", 0), out["s"]) == (r["blank"], [257])
                    and [x["b"] in self.coins for x in line["in"]] == [True]
                ):
                    r["ruled"] = out["b"]
        for r in self.regions if self.ticks and self.reads_open else ():
            self.follow_blank(r, line)

    @kept
    def blank(self):
        """Regions that only another model's program can show."""
        return {r["name"] for tick in self.ticks for r in tick.regions if "used" not in r}

    def check_table(self, table, tick, following):
        if table not in self.blank():
            super().check_table(table, tick, following)

    @kept
    def fixed(self, target):
        if target[1] in self.hashed or target[1] not in {r["name"] for tick in self.ticks for r in tick.regions}:
            return super().fixed(target)
        return max(
            (self.fixed(("table", piece)) for r, piece in self.pieces.values() if r["name"] == target[1]), default=0
        )

    def on_sumcheck(self, line):
        """Each piece's claims have their own pages of a region's product."""
        for theta, own in (s["in"] for s in line["summands"] if len(s["in"]) == 2):
            for start, n, piece in self.own.pop(self.laid_at.get(own["b"], own["b"]), ()):
                need(theta["b"] in self.open, "weights on pages depend on secrets")
                self.weigh(
                    self.read({"b": self.laid_at.get(theta["b"], theta["b"]), "o": start}, n=n), ("table", piece)
                )
                self.virtual[own["b"]] = []
        super().on_sumcheck(line)

    def add_pieces(self):
        for (name, _), (r, piece) in self.pieces.items():
            tick = self.tick_of[piece] = self.tick_of[r["name"]]
            if r["name"] in self.hashed:
                self.hashed[piece] = self.hashed[r["name"]]
                if name != r["name"]:
                    need(
                        self.laid_at.get(name) == (r["name"], 256 * r["A"] * int(piece.rpartition("@")[2])),
                        "a piece lies on other pages",
                    )
                    self.named[name] = piece
            else:
                need(r["name"] in tick.copies, f"{r['name']} has no drawn copy")
                (copy, draws), self.named[name] = tick.copies[r["name"]], piece
                tick.copies[piece] = piece.replace(r["name"], copy), draws
        self.named |= {name: self.pieces[spot][1] for name, spot in self.laid_at.items() if spot in self.pieces}

    def follow_blank(self, r, line):
        """From the rule on blank pages' G to the weights on the squares of u, for all pages."""
        out, dims, last = line["out"], line["dims"], (line["in"][-1:] or [{}])[0] if line["op"] == "sum" else line["in"]
        if line["op"] == "index" or (spot := (last.get("b"), last.get("o", 0))) not in (
            (r.get("ruled"), r["blank"]),
            r.get("at"),
        ):
            return
        if dims == [256, 256]:
            r["kind"] = out.get("o", 0) // out["s"][0] ** 2
        elif dims in ([2], [r["pages"], 2]):
            r["at"] = out["b"], out.get("o", 0)
        elif line["op"] == "copy" and spot == r["at"]:
            block = self.ticks[-1].numbering.block
            r["squared"] = prod(dims) * self.cards == self.ticks[-1].sides * r["pages"] * ceil(
                r["A"] / block
            ) * block and last["s"] == [2 * (n == r["pages"] and s > 0) for n, s in zip(dims, last["s"])]

    def conclude(self):
        for tick in (tick for tick in self.ticks if tick.regions):
            ranges = sorted(chunks for chunks, *_ in tick.chunks)
            need(
                len(ranges) == len(tick.places) and all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:])),
                f"{tick.tag}: chunks share their last coins",
            )
            for r in tick.regions:
                first, n = r["z"][1], 256 * r["pages"]
                need(
                    any(
                        end - start == r["pages"] and [area, count] == [(first, first + n), n]
                        for (start, end), area, count in tick.chunks
                    ),
                    f"{r['name']}: some pages aren't shown whole",
                )
                need(r.get("squared"), f"{r['name']}: blank pages are free")
        super().conclude()

    def check_class(self, lines):
        """The class's program has the model's schedule, and tests all labels. That both compute the same is for the blind comparison."""
        trees, made, sizes, q, random = {}, defaultdict(list), {}, SMALL, np.random.default_rng()
        need([y for x in lines for y in heard(x, trees)] == self.heard, "the class has another schedule")
        last = max((time for time, x in enumerate(lines) if x["op"] == "lanes"), default=0)
        if self.told or not self.header["toy"]:
            ties = self.weighing.get(("weights", "master/" * self.once + "words"), ())
            need(
                all(x["first"] + x["n"] <= self.told for x in lines if x["op"] == "words"),
                "some words aren't committed",
            )
            need(
                any(
                    m.time > self.committed[self.tape.sheet] if self.tape else m.kind == "rule" and m in self.on_told
                    for m in ties
                ),
                "the words aren't tied to their commitment",
            )
        zeros, tossed = set(), {x["out"] for x in lines if x["op"] == "coins"}
        for time, x in enumerate(lines):
            if "who" in x:
                plain(x, factors(x), zeros, tossed)
            sizes[x.get("name")] = x.get("n")
            x = {"op": "coins", "out": x["r"]["b"]} if x["op"] == "sumcheck" else x
            made[named(x.get("out", 0))[0]] += [x | {"time": time}] * (x["op"] != "coins" or time > last)

        @cache
        def sources(name):
            """The words, and the coins after the last lanes, that decide it, or None among them."""
            found = [
                (
                    {name}
                    if x["op"] in ("words", "coins")
                    else inputs(x) - {name} if x["op"] in ("sum", "eq", "const") else {None}
                )
                for x in made[name]
            ]
            return set().union(*found or [{None}])

        def inputs(x):
            return set().union(
                *(sources(v["b"]) for v in (x["in"] if x["op"] == "sum" else [x[key] for key in x.keys() & {"r"}]))
            )

        def at(view, dims):
            return view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(dims)))

        def term(x):
            return reduce(
                lambda a, v: a * value(v["b"])[at(v, x["dims"])] % q, x["in"], np.full(x["dims"], small(x["scale"]))
            )

        @cache
        def value(name):
            """Modulo a small prime, for random words and coins."""
            out = np.zeros(sizes[name], int)
            for x in made[name]:
                if x["op"] == "sum":
                    out[at(x["out"], x["dims"])] *= x["add"]
                    np.add.at(out, at(x["out"], x["dims"]), term(x))
                elif x["op"] == "eq":
                    r = value(x["r"]["b"])[x["r"].get("o", 0) :][: (x["n"] - 1).bit_length()]
                    out = reduce(lambda a, y: np.concatenate([a * (1 - y) % q, a * y % q]), r, np.ones(1, int))[
                        : x["n"]
                    ]
                else:
                    out = (
                        np.array([*map(small, x["data"])])
                        if x["op"] == "const"
                        else random.integers(q, size=out.size)
                    )
                out %= q
            return out

        coins, late = [], [x for x in lines[last:] if x["op"] == "sum"]
        labels = [
            x["out"]["b"] for x in lines if x["op"] == "words" and x["out"]["b"].startswith("pages") and not self.once
        ]
        for name in labels:  # The one-time program shows that they are bits.
            terms = [
                x for x in late if x["out"]["b"].startswith("phi.") and name in inputs(x) and None not in inputs(x)
            ]
            need(
                len(terms) == 1 and made[(coin := terms[0]["in"][0])["b"]][0]["op"] == "coins",
                f"{name}: labels are free",
            )
            [(dims, slope)] = [
                (x["dims"], x["in"][1]["b"]) for x in late if len(x["in"]) == 2 and x["in"][0]["b"] == name
            ]
            x, point = value(name)[1::2].reshape(dims[0], -1), made[slope][0]["in"][0]
            r = value(point["b"])[point.get("o", 0) :][: x.shape[1]]
            eq = reduce(lambda a, y: a * y % q, ((x * r % q * 2 - x + 1 - r) % q).T)
            need(
                made[point["b"]][0]["op"] == "coins" and made[point["b"]][0]["time"] < made[coin["b"]][0]["time"],
                f"{name}: the point isn't random, or the coin is older",
            )
            need(
                (eq.sum() % q * value(coin["b"])[coin.get("o", 0)] + term(terms[0]).sum()) % q == 0,
                f"{name}: labels may repeat",
            )
            coins.append((coin["b"], coin.get("o", 0)))
        need(len({*coins}) == len(coins), "the labels' tests share coins")
        need(labels or not any(tick.regions for tick in self.ticks), "regions have no labels")
