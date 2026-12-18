# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Ticks: check sums, the index, short coins, draws and copies (spec/PROTOCOL.md, sections 6, 7 and 10)."""

import re
from collections import defaultdict
from math import ceil, inf, log2, prod
from types import SimpleNamespace

import numpy as np

from plan.audit.common import CHAIN, FIXED, PRIME, RING, TOY_DISTANCE, Mark, named, need, numbering


class Ticks:
    def on_placefolds(self, line):
        self.packs[line["out"]["b"]] = line["planes"]["b"]

    def on_values(self, line):
        if (table := line["planes"]["b"]) in self.random:
            self.secrets.take(line["planes"], [self.buffers[table]["n"]], self.cards)
            self.mask_bits[line["out"]["b"]] = table
        if line["out"]["b"].startswith("words."):
            self.on_placefolds(line)

    def on_matrix(self, line):
        sizes = self.sizes[line["out"]] = [
            line["slots"],
            *(d[key] for d in line["dealings"] for key in ("k", "block")),
            line["range"],
        ]
        self.room[line["out"]] = 2 ** (line["width"] - 1), max(
            d["block"] * (line["range"] // 2) << d["k"] - 2 for d in line["dealings"]
        )
        self.fixed_as[line["out"]] = *sizes, line["fixed"]
        if "signs" in line:
            need(line["key"] == "master2" and line["who"] == "p", "a matrix's signs aren't the master's secret")
            self.secrets.claim(False, line["signs"], "signs")
            self.signed.add(line["out"])
            self.periods.add(line["period"])

    # The index (PROTOCOL.md, section 10)

    def on_planes(self, line):
        self.indexed.setdefault(
            key := self.fixed_as[line["matrix"]], how := (len(self.indexed), line["bits"], line["block"])
        )
        need(self.indexed[key][1:] == how[1:], "a matrix is indexed in two ways")
        self.signs[line["out"][0]] = key
        self.signed |= {line["out"][0]} if line["matrix"] in self.signed else set()
        self.keyless.update(line["out"])
        columns = [key[0], *(16 * (key[0] >> k) for k in key[1:7:2])]
        self.placed |= {name: (name, 0, n // self.cards) for name, n in zip(line["out"], columns)}
        self.index_tensors["index/matrices"] = self.index_tensors["index/matrices"] * bool(self.indexed[key][0]) + line["out"]
        self.on_forward(line)

    def follow_signs(self, line):
        """The planes' first row has them until it is cleared. Nothing else secret may reach the index's rows."""
        if line["out"]["b"].startswith("long rows."):
            pitch = line["out"]["s"][0] if line["dims"][1:] else self.placed.get(line["in"]["b"], [0])[-1]
            self.placed[line["in"]["b"]] = line["out"]["b"], line["out"].get("o", 0), pitch
        if line["in"]["b"] not in self.keyless:
            self.keyless.discard(line["out"]["b"])
        need(line["in"]["b"] not in self.signed & self.signs.keys(), "the index shows the signs")
        if (out := line["out"])["b"] in self.signed and line["in"]["b"].startswith("zeros."):
            if self.span(out, line["dims"]) == (0, self.signs[out["b"]][0] // self.cards) == (0, prod(line["dims"])):
                self.signed.remove(out["b"])
                self.unhidden[out["b"]] = out["b"] in self.keyless

    def on_forward(self, line):
        if line["op"] == "forward":
            self.spent.setdefault("ahead of the index's end", self.summed)
        for name in line["out"]:
            self.write({Mark("index", name, 0)}, {"b": name}, n=inf)

    def check_index(self):
        need(
            all(key in self.indexed for tick in self.ticks for key in tick.fixed), "a tick's matrix isn't in the index"
        )
        kept = {tree.keep for tree in self.trees.values()}
        signs = self.ticks and self.check_signs()
        need(self.once or not self.ticks or self.second_rows, "there is no second stack")
        need(
            self.header.get("link") and not kept & self.index_tensors.keys()
            or ("index" in self.header) == bool(kept & self.index_tensors.keys()),
            "the index has no frame",
        )
        late = lambda mark: self.tape and mark.time > self.tape.x.time
        for mark in (m for m in self.reach if m.kind == "open"):
            ends = {t for t in self.reach[mark] if t[0] != "sheet"}
            need(
                (
                    not ends and any(mark in x["signs"] for x in self.terms[signs, 1])
                    if mark.name.endswith("/signs")
                    else ends == {("weights", "index/tape" if late(mark) else "index/matrices")}
                ),
                f"the term of a public operand ends on {self.reach[mark]}",
            )
        if self.tape:
            read = {name for m in self.reach if m.kind == "open" for _, name in self.reach[m] if name.endswith("/tape")}
            need(read == {"index/tape"}, "the closing reads another tape")

    def check_signs(self):
        """They have a sheet of their own, which precedes the ticks. Its one term on squares weighs a whole period,
        behind the ticks and all sum-checks that precede those over the matrices."""
        sheets = [x for x in self.committed if x.startswith("signs.")]
        need(len(sheets) == 1 and self.committed[sheets[0]] < self.ticks[0].began, "the signs aren't committed")
        need(len(self.periods) == 1, "the signs have two periods")
        [sheet], [period] = sheets, self.periods
        ended = max(self.spent.get(x, inf) for x in ("ahead of the index's end", *(("opened", tick.u) for tick in self.ticks)))
        need(
            [x.get("scale", 1) for x in self.terms[sheet, 2]] == [1]
            and [(a, b) for a, b, time in self.squares_on[sheet] if time > ended]
            == [(0, period // self.cards)],
            "the signs are free",
        )
        need(
            all(self.area(x) == (0, period // self.cards) and "signs" in x for x in self.terms[sheet, 1]),
            "the signs have other terms",
        )
        need(
            self.on_signs and self.on_signs == set().union(*(x["signs"] for x in self.terms[sheet, 1])),
            "a claim on the signs is left out",
        )
        return sheet

    def on_sums(self, line):
        matrices = {line[key]: side for side, key in enumerate(("matrix", "upper")) if key in line}
        sides, sizes = 1 + ("upper" in line), self.sizes[line["matrix"]]
        need(
            [self.sizes[name] for name in matrices] == [sizes] * sides,
            "each side needs its own matrix, both of one size",
        )
        need(all(t["R"] <= line["rows"] for t in line["tables"]), "some rows have no check sums")
        need(all(half > sides * most for half, most in map(self.room.get, matrices)), "a check sum may not fit")
        fixed = [self.fixed_as[name] for name in matrices if name in self.fixed_as]
        ladder = [[*map(int, row.split())] for row in FIXED.read_text().splitlines()[1:]]
        need("held" in line and 0 < line.get("hashed", 0) < 16, "no check sums are held")
        hashed = [line["hashed"]]  # Its line certifies these to two thirds of the distance.
        need([key[-1] for key in fixed] == [*range(sides)], "the sides need two fixed matrices")
        self.standing |= {
            i: 2.0 ** -row[13] for i, row in enumerate(ladder * 2)
        }  # A provider may pick its sizes after seeing all.
        distance = max(
            (row[12] for row in ladder if row[:8] == sizes and row[11] >= sides and hashed == row[14:]),
            default=TOY_DISTANCE * self.header["toy"] + 1,
        )
        need(
            all((1 - 1 / row[8]) ** (row[12] // 3) > 2**-113 for row in ladder),
            "a distance passes what the list was tried for",
        )
        self.ticks.append(
            SimpleNamespace(
                tag=line["tag"],
                began=self.time,
                places={t["planes"]["b"]: t["places"] for t in line["tables"]},
                sides=sides,
                Y=line["out"]["b"],
                matrices=matrices,
                untested={*matrices},
                e=(distance - 1) // 3,
                psi={},
                read={},
                left={},
                copies={},
                g=1,
                times=1,
                toss=None,
                apart=False,
                absent=[],
                alone=[],
                on_u={},
                Z=None,
                on_Z=set(),
                on_G=set(),
                fixed=fixed,
                hashed=line["hashed"],
                blocks=[ceil((k + 1) * (sizes[0] >> k) / c) for k, c in zip(sizes[1:7:2], sizes[2:7:2])],
                offset=self.room[line["matrix"]][0],
                first=None,
                since=[],
                fold=None,
            )
        )
        self.ticks[-1].rows = line["rows"]
        self.ticks[-1].R = {t["planes"]["b"]: t["R"] for t in line["tables"]}
        self.offsets.clear()
        self.ticks[-1].numbering = numbering(line)
        need(
            max(t["first"] for t in line["tables"])
            < line["numbers"]
            <= sizes[0]
            >= sum(t["places"] for t in line["tables"]),
            "a tick has more places than its matrix has slots",
        )
        need(not {"shelves", "shelf", "base"} & {*line}.union(*line["tables"]), "ticks have no shelves")

    def on_gram(self, line):
        table = line["planes"]["b"]
        if "psi" in line and line["psi"]["b"] in self.residue_bits:
            self.dense_sums.setdefault(line["L"]["b"], {})[line["L"].get("o", 0) // 128] = table
            return self.weigh(self.residue_bits[line["psi"]["b"]], ("table", table))
        self.ticks[-1].read[table] = self.time
        if "mix" in line:
            self.ticks[-1].psi[table], self.levels[line["L"]["b"]] = (
                self.tossed[self.unrolled[line["psi"]["b"]]].time,
                line,
            )
        elif "psi" in line:
            self.ticks[-1].psi[table], self.subsets_of[line["L"]["b"]] = self.coins[line["psi"]["b"]][0], (
                table,
                line["psi"]["b"],
            )
        zs = [claim["z"] for claim in line["claims"]]
        for claim in line["claims"]:
            self.weigh(self.read(claim["wa"], n=max(2, line["A"])) | self.read(claim["wl"], n=32), ("table", table))
        for z in zs:
            self.claims[z["b"]].append((z.get("o", 0), z.get("o", 0) + line["J1"] * line["J2"] * line["R"], table))
            self.ticks[-1].z = z["b"]

    # Short coins (MACHINE.md, section 12)

    def on_bytes(self, line):
        self.tossed[line["out"]], self.range[line["out"]] = self.rounds[-1], 64 if "packed" in line else 256
        self.write({Mark("vector", line["out"], self.time)}, {"b": line["out"]}, n=inf)

    def on_unroll(self, line):
        source, out = line["in"], named(line["out"])[0]
        bits = line["n"] * line["width"] if "n" in line else 3**7 * self.buffers[out]["n"] // 128
        need(
            source.get("c", 0) * 8 == bits * self.buffers[out].get("each", False)
            and self.span(source, n=bits // 8)[1] <= self.buffers[source["b"]]["n"],
            "bits are shared, or missing",
        )
        self.unrolled[out] = source["b"]
        if line.get("width") == 8:
            if self.tossed[source["b"]].time > self.committed.get(
                vars(self.ticks[-1]).get("u"), inf
            ):  # Only this tick's bytes can give its draw.
                self.offsets[out] = SimpleNamespace(
                    toss=source["b"],
                    byte=np.arange(line["n"]) + source.get("o", 0),
                    size=np.full(line["n"], g := self.range[source["b"]]),
                    g=g,
                    even=True,
                )
            return self.write({Mark("draw", source["b"], 0)}, {"b": out}, n=inf)
        self.write(self.read(source), {"b": out}, n=inf)

    def on_windows(self, line):
        source, out = line["in"], self.buffers[line["out"]]
        if out["kind"] == "bits":
            return self.on_unroll(line)
        need(
            source.keys() == {"b"}
            and self.buffers[source["b"]]["n"]
            == 3**7 * ceil(out["n"] // 192 * (self.cards if out.get("each") else 1) / 512),
            "bits are missing",
        )
        self.unrolled[out["name"]] = source["b"]
        self.write(self.read(source), {"b": out["name"]}, n=inf)

    def on_raise(self, line):
        tick, gram, out = self.ticks[-1], self.levels.pop(line["in"]["b"]), line["out"]["b"]
        B = [self.unrolled[x["b"]] for x in (gram["psi"], gram["mix"], line["mix"])]
        sizes = [self.buffers[x["b"]]["n"] for x in (gram["psi"], gram["mix"], line["mix"])]
        need(
            sizes[0] == 32 * gram["period"]
            and sizes[1] >= 1280 * ceil(gram["A"] / gram["period"])
            and sizes[2] == 1920 * line["pitch"],
            "a level has too few coins",
        )
        need(8 * self.buffers[B[2]]["n"] >= sizes[2] or line["pitch"] % 64 == 0, "the groups' windows differ")
        need(
            (line["chunks"], line["R"]) == (gram["J1"] * gram["J2"], gram["R"]) and line["R"] <= line["pitch"],
            "subset sums leave out some bits",
        )
        level = self.levels.setdefault(out, SimpleNamespace(B=B, tick=tick, end=0))
        need(
            level.B == B and level.tick is tick and not self.read(line["out"], n=192 * line["chunks"]),
            "two tables share their last coins",
        )
        level.end, tick.left[gram["planes"]["b"]] = max(
            level.end, line["out"].get("o", 0) + 192 * line["chunks"]
        ), Mark("chain", out, self.time)
        self.write({tick.left[gram["planes"]["b"]]}, line["out"], n=192 * line["chunks"])

    def end_chain(self, line, B4, L3):
        level, Z = self.levels[L3["b"]], line["out"]["b"]
        need(not any(isinstance(x, dict) for x in self.levels.values()), "a table is left out of the chain")
        shape = sorted(x for x in zip(line["dims"], B4["s"], L3["s"], line["out"]["s"]) if x[0] > 1)
        n = prod(line["dims"]) // 2304
        need(
            shape == sorted([(12, 0, 1, 1), (12, 1, 0, 12), (16, 12, 12, 144), *[(n, 192, 192, 0)] * (n > 1)])
            and {*B4, *L3} <= {"b", "s", "o"},
            "the last level is laid differently",
        )
        need(
            not any(x.get("o") for x in (B4, L3, line["out"])) and 192 * n >= level.end and not hasattr(level, "Z"),
            "the last level leaves out some chunks",
        )
        need(len({*level.B, self.unrolled[B4["b"]]}) == 4 and self.buffers[B4["b"]]["each"], "levels share their coins")
        self.add_subsets(Z, *level.B, self.unrolled[B4["b"]])
        level.Z = level.tick.Z = Z
        self.tests[Z] = 2304 // self.cards, CHAIN, level.tick

    def on_ring(self, line):
        if not line["rows"] * line["len"]:
            return
        b, runs = [line[key] for key in ("b1", "b2", "b3")], ceil(line["rows"] / line["run"])
        need(
            all(
                self.span(x, n=n)[1] <= self.buffers[x["b"]]["n"]
                for x, n in zip(b, (16 * line["len"], 31 * line["run"], 61 * runs))
            ),
            "some entries have no polynomial",
        )
        first, taken = b[2].get("o", 0) // 61, self.rings[b[2]["b"]]
        need(
            len({x["b"] for x in b}) == 3 and all(end <= first or first + runs <= start for start, end, _ in taken),
            "polynomials are shared",
        )
        taken.append((first, first + runs, line["out"]["b"]))
        self.tested_in[line["in"]["b"]] = line["out"]["b"]
        self.parts.update(
            {(b[2]["b"], run): (line["out"]["b"], line["out"].get("o", 0)) for run in range(first, first + runs)}
        )
        self.add_subsets(line["out"]["b"], *(x["b"] for x in b))
        self.tests[line["out"]["b"]] = self.buffers[line["out"]["b"]]["n"], RING, None

    def join_parts(self, line, runs, coins):
        """Each further Z has a coin of its own. It weighs several tensors, and is no rule on them."""
        (name, fixed), time = self.ring_of[runs["b"]], self.coins[coins["b"]][0]
        for i, part in enumerate(self.lists[coins["l"]["b"]]):
            Z, coin = self.parts.get((name, runs.get("o", 0) + i)), (coins["b"], coins.get("o", 0) + part)
            need(
                time > fixed and (self.region_of and not Z or self.spent.setdefault(("part", coin), Z) == Z),
                "two sums share a coin, or it is drawn before them",
            )
            self.spent["narrow", Z and Z[0]] = True
        self.write(self.read(runs, line["dims"]) | {Mark("vector", coins["b"], time)}, line["out"], line["dims"])

    def on_weigh(self, line):
        marks = self.read(line["in"]) | self.read(line["w"], n=inf)
        if taken := self.rings.get(name := line["in"]["b"]):  # at the point that joins Z
            fixed = max(self.committed.get(sheet, 0) for sheet, (Z, _) in self.subsets.items() if Z == taken[-1][2])
            need(
                min(m.time for m in marks if m.name in self.coins) > fixed > 0 and line["len"] == 61,
                "a polynomial is joined before it is committed",
            )
            self.ring_of[line["out"]["b"]] = name, fixed
            for first, end, _ in taken:
                self.write(
                    {Mark("rule", (name, first), self.tossed[name].time)}, line["out"] | {"o": first}, n=end - first
                )
        self.write(marks, line["out"], n=line["n"])

    def on_lanes(self, line):
        tick, lam = self.ticks[-1], line["lambda"]["b"]
        places = [(t["planes"]["b"], t["J1"] * t["A"] * t["J2"]) for t in line["tables"]]
        need(places == list(tick.places.items()) and tick.psi.keys() == tick.places.keys(), "a tick's tables differ")
        need(numbering(line) == tick.numbering, "a tick's places have two numberings")
        tick.points = {
            t["planes"]["b"]: [self.read(t["claims"][-1][key], n=2) for key in ("wa", "wl")]
            for t in line["tables"]
            if t["claims"] and self.roots
        }
        need(line.get("sides", 1) == tick.sides, "a tick's sides differ")
        k = 5 + int(log2(self.cards // tick.sides))
        if self.ticks[1:]:
            self.close_claims(self.ticks[-2])
        uniform = {m.name for m in self.read(line["lambda"], n=inf)} & self.coins.keys()
        need(
            len(uniform) == 1 and lam not in uniform and tick.first and {"along", "at", "pads", "told"} <= line.keys(),
            "a tick has no samples, or no uniform corners",
        )
        [uniform] = uniform
        R = self.buffers[lam]["n"]
        need(self.fresh(uniform, 2 * R) and R == tick.rows, "two corners must be uniform")
        time, its_round = self.coins.pop(uniform)  # From here on lambda is part of what rules say.
        self.marks.pop(lam)
        need(
            its_round.time > self.committed.get(tick.z, max(tick.read.values())),
            "lambda's coins come before the tables are read",
        )
        need(len(made := self.makers[lam]) == 1 and len(made[0]["in"]) == 2, "lambda isn't a fold of the corners")
        [mix] = made
        corners, on_corner = (self.makers[x["b"]] for x in mix["in"][::-1])
        M = mix["in"][1]["b"]
        need(
            line["lambda"] == {"b": lam}
            and [mix[key] for key in ("dims", "out", "scale", "add")] == [[4, R], {"b": lam, "s": [0, 1]}, 1, False]
            and [x | {"b": 0} for x in mix["in"]] == [{"b": 0, "s": [1, 0]}, {"b": 0, "s": [R, 1]}]
            and all(self.span(x["out"], x["dims"])[1] <= 2 * R for x in corners[:-1])
            and [corners[-1][key] for key in ("op", "dims", "in", "out")]
            == ["copy", [2, R], {"b": uniform, "s": [R, 1]}, {"b": M, "o": 2 * R, "s": [R, 1]}],
            "two corners must be uniform",
        )
        need(
            all(
                self.drawn(m) < its_round.time
                for (_, end), marks in self.marks[M].items()
                if end <= 2 * R
                for m in marks
            ),
            "the other corners come after them",
        )
        public = [x for _, x in tick.since if "v" in x.get("who", "")]
        need(
            [x["op"] for x in public if uniform in named(x)] == ["coins", "copy"]
            and [x for x in public if M in named(x)] == [*corners, mix],
            "the corners weigh something else",
        )
        need(
            [[x.get(key) for key in ("op", "n", "out")] for x in on_corner] == [["eq", 4, {"b": mix["in"][0]["b"]}]]
            and on_corner[0]["r"].keys() == {"b"}
            and self.buffers[point := on_corner[0]["r"]["b"]]["n"] == 2
            and point in self.left_by,
            "the corners aren't folded in two rounds",
        )
        [rounds] = [x for at, x in tick.since if at == self.left_by[point]]
        need(
            (rounds["rounds"], rounds["r"], rounds["phi"], rounds["work"]) == (2, {"b": point}, line["phi"], line["work"])
            and all("prime" not in x and self.buffers[x["r"]["b"]]["kind"] == "field" for x in (rounds, line))
            and all(
                s["dims"] == [{"n": 4, "at": 0}] and v["b"].startswith("const.") != v["secret"] == (v["s"] == [0])
                for s in rounds["summands"]
                for v in s["in"]
                if not (v["secret"] and v["b"].startswith("const."))
            ),
            "the corners' rounds have other weights, or another work than the lanes'",
        )
        need(time < tick.first.time < self.left_by[point], "the corners' samples come at the wrong time")
        need(line["out"]["b"] not in self.committed, "root E comes before the lanes' end")
        folds = [r for r in self.rounds if r.time == self.left_by[point]][-2:]
        tick.on_corners, tick.asked = self.number(mix["in"][0]["b"], self.time), its_round.time
        self.numbered[mix["in"][0]["b"]] = tick.on_corners
        del self.makers[mix["in"][0]["b"]]
        self.masked_rounds(line, k, 2, 0, 0)
        tick.u, tick.folds, tick.start = line["out"]["b"], folds + self.rounds[-k:], line["out"].get("o", 0)
        self.begin_samples(line, tick, k, uniform)
        self.begin_fold(line, tick, k)
        tick.sampled = its_round
        self.retired |= {uniform, M}

    def on_transpose(self, line):
        slots, *sizes = self.sizes[line["matrix"]]
        if line["out"]["b"].startswith(
            "signed column."
        ):  # The prover's part of an operand, whose term must end on the index.
            return need(line["who"] == "p", "the verifier applies a matrix")
        need(
            self.filled[line["zeta"]["b"]]
            == sum(16 * ceil((k + 1) * (slots >> k) / c) for k, c in zip(sizes[:6:2], sizes[1::2])),
            "some check sums have no weights",
        )
        tick = self.ticks[-1]
        marks = sorted((m for m in self.read(line["zeta"], n=inf) if m.kind == "vector"), key=lambda m: m.time)
        need(len(marks) == 3, "zeta has coins of other tosses")  # the samples' points, zeta, and the coins that join the samples
        marks = [m for m in marks if m.name not in self.weighed_by]
        need(len(marks) == 1, "the samples aren't joined")
        [tick.zeta] = marks
        n, side = tick.numbering, tick.matrices.get(line["matrix"])
        need(
            side is not None
            and line["block"] == n.block
            and line["places"] == [n.count]
            and line["out"].get("o", 0) == tick.start + side * n.count // self.cards,
            "the check sums differ",
        )
        if tick.untested == tick.matrices.keys():
            self.check_held_sums(tick, line["zeta"]["b"])
            self.check_zeta(tick, line["zeta"]["b"])
            tick.on_u, tick.on_sums = line["out"], line["zeta"]
        need(line["zeta"] == tick.on_sums == {"b": line["zeta"]["b"]}, "the sides have other weights")
        tick.untested.discard(line["matrix"])
        need(tick.zeta.time > self.committed[tick.u], "zeta comes before root E")
        kinds = {m.kind for m in self.read(line["zeta"], n=inf) if m.time > self.committed[tick.u]}
        need("eq" not in kinds or kinds & {"rule", "pair"}, "zeta adds up to 1")
        self.write({tick.zeta}, line["out"])

    def apart(self, views, dims, each, makers=None):
        """If the product of these views tells all indices apart, the runs of coins in it, and whether one is a plain factor."""
        runs, plain, covered, sizes = [], False, set(), [self.cards, *dims]
        for x in views:
            name, least = x["b"], 1
            for step, n, i in sorted(
                zip([inf if self.buffers[name].get("each") else x.get("c", 0), *x["s"]], sizes, range(99))
            ):
                if n > 1 and step:
                    if step < least or i in covered:
                        return None
                    least, covered = step * n, covered | {i}
            made = (makers or self.makers).get(name, ())
            if name in self.toss_of:
                own = [(name, *self.span(x, dims))], True
            elif len(made) == 1 and (y := made[0])["op"] == "eq" and y["r"]["b"] in self.toss_of:
                own = [(y["r"]["b"], first := y["r"].get("o", 0), first + (y["n"] - 1).bit_length())], False
            else:
                dense = (
                    len(made) == 1
                    and y["op"] == "sum"
                    and prod(y["dims"]) == self.buffers[name]["n"] == self.span(y["out"], y["dims"])[1]
                )
                own = dense and self.apart(y["in"], y["dims"], self.buffers[name].get("each"), makers)
            if not own or "l" in x:
                return None
            runs, plain = runs + own[0], plain or own[1]
        runs = sorted(x for x in runs if x[1] < x[2])
        if covered >= {i for i, n in enumerate(sizes) if n > 1 and (i or each)} and all(
            a[0] != b[0] or a[2] <= b[1] for a, b in zip(runs, runs[1:])
        ):
            return runs, plain

    def note_join(self, line):
        """Terms whose weights are fresh and differ for all words, by where they lie."""
        views, out, dims, tick = line["in"], line["out"], line["dims"], self.ticks and self.ticks[-1]
        step = views[-1] if views[-1]["b"] in self.steps else None
        if tick and line["who"] == "v" and (twin := line | {"who": "p", "out": out | tick.on_u}) in tick.alone:
            tick.alone.remove(twin)
            self.twin_of[out["b"]] = tick
        found = "l" not in out and self.apart(
            views[: len(views) - bool(step)], dims, self.buffers[out["b"]].get("each")
        )
        if found and found[1]:
            time = min(self.toss_of[name].time for name, *_ in found[0])
            self.joins[out["b"], *(span := self.span(out, dims)), prod(dims)] += [time] * (not step)
            self.dense_joins[out["b"]] += [(*span, time)] * (not step and span[1] - span[0] == prod(dims))
            if (
                tick
                and hasattr(tick, "zeta")
                and time > self.committed[tick.u]
                and len(views) == 3 + bool(step)
                and dims[-1] * self.cards == tick.numbering.block
                and out["b"] == tick.on_u["b"]
            ):
                at = (
                    out.get("o", 0)
                    - tick.start
                    + sum(s * i for s, i in zip(out["s"], np.indices(dims[:-1])))
                    + np.zeros(1, int)
                )
                tick.alone += [line] * (line["who"] == "p")  # The verifier must have the same line.
                tick.absent.append(
                    (
                        sorted(at.ravel() // dims[-1]),
                        step and (step.get("o", 0), step.get("c", dims[-1]), self.steps[step["b"]]),
                        views[1]["b"],
                        self.span(views[1], dims),
                    )
                )
        if "l" in out and tick and any(x.toss in self.read(out["l"], dims) for x in self.ticks[-2:]):
            [drawn], made = [x for x in self.ticks[-2:] if x.toss in self.read(out["l"], dims)], self.makers[
                views[0]["b"]
            ][1:]
            parts = sorted((x["in"][-1]["b"], *self.span(x["in"][-1], x["dims"])) for x in made if x["op"] == "sum")
            if out["b"] == drawn.on_u["b"] and all(a[0] != b[0] or a[2] <= b[1] for a, b in zip(parts, parts[1:])):
                weighed = np.zeros(drawn.used.size, int)
                for x in (
                    x for x in made if self.joins[x["out"]["b"], *self.span(x["out"], x["dims"]), prod(x["dims"])]
                ):
                    np.add.at(
                        weighed,
                        x["out"].get("o", 0) + sum(s * i for s, i in zip(x["out"]["s"], np.indices(x["dims"]))),
                        1,
                    )
                drawn.apart = (weighed[drawn.used > 0] == 1).all()

    def on_at(self, line):
        for s in line["summands"]:
            self.twin_of.pop(s["in"][0]["b"], None)

    def check_absent(self, tick):
        block, count, wanted, used = tick.numbering.block, tick.numbering.count // tick.numbering.block, [], 0
        for first, J1, A, J2 in sorted(tick.numbering.tables):
            wanted.append((range(used, first // block), None))
            used = first // block + J1 * J2 * (n := ceil(A / block))
            wanted += [
                (
                    range(first // block + n - 1, first // block + J1 * J2 * n, n),
                    (-A % block, block // self.cards, block),
                )
            ] * bool(A % block)
        wanted = [
            ([s * count + i for s in range(tick.sides) for i in blocks], step)
            for blocks, step in [*wanted, (range(used, count), None)]
            if blocks
        ]
        found = sorted(x[2:] for x in tick.absent if x[:2] in wanted)
        need(
            not tick.alone
            and tick not in self.twin_of.values()
            and len(found) == len(wanted)
            and all(a[1][1] <= b[1][0] for a, b in zip(found, found[1:])),
            f"{tick.tag}: u is free where a number has no place",
        )

    def products(self, name, tick):
        """For each entry, a product of coins and eq factors: rows for a hash of it, a hash of its eq's variables, and its degree.
        Entries with the same variables and different products are linearly independent. What is 0, or of another form, has degree -1.
        """

        def at(view):
            return view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(x["dims"], sparse=True)))

        def mixed(i):
            return (i * 0x1E3779B97F4A7C15 ^ i * 0x1E3779B97F4A7C15 >> 29) * 0x3F58476D1CE4E5B9

        if name in tick.products:
            return tick.products[name]
        n = self.buffers[name]["n"]
        if name in self.toss_of:
            i = (len(tick.products) << 32) + np.arange(n)
            return tick.products.setdefault(name, np.stack([mixed(i), 0 * i, 0 * i + 1]))
        out = tick.products[name] = np.zeros((3, n), int) - 1
        for x in self.makers[name]:
            if x["op"] == "const":
                out[:] = 0
                out[2, [int(c) % PRIME == 0 for c in x["data"]]] = -1
            elif x["op"] == "zero":
                out[2] = -1
            elif x["op"] == "eq":
                k, first = (x["n"] - 1).bit_length(), x["out"].get("o", 0)
                key, known, degree = self.products(x["r"]["b"], tick)[:, x["r"].get("o", 0) :][:, :k]
                need(
                    len({*key}) == k and (degree == 1).all() and not known.any(), "a point on check sums repeats a coin"
                )
                bits = np.arange(x["n"])[:, None] >> np.arange(k) & 1
                for row, value in zip(out, (mixed(key + 1 + bits).sum(1), key.sum(), k)):
                    row[first : first + x["n"]] = value
            elif x["op"] in ("sum", "copy"):
                views = x["in"] if x["op"] == "sum" else [x["in"]]
                if any(v["b"] in self.weighed_by for v in views):  # See check_held_sums.
                    out[2, at(x["out"])] = -1
                    continue
                need(
                    not x.get("add")
                    and int(x.get("scale", 1)) % PRIME
                    and all({*v} <= {*"bos"} for v in (x["out"], *views))
                    and not any(d > 1 > s for d, s in zip(x["dims"], x["out"]["s"])),
                    "weights on check sums aren't products",
                )
                f = np.stack([self.products(v["b"], tick)[:, at(v) + np.zeros(x["dims"], int)] for v in views])
                out[:, at(x["out"]) + np.zeros(x["dims"], int)] = np.stack(
                    [f[:, 0].sum(0), f[:, 1].sum(0), np.where(f[:, 2].min(0) < 0, -1, f[:, 2].sum(0))]
                )
        return out

    def check_zeta(self, tick, name):
        tick.products = {}
        key, known, degree = self.products(name, tick).reshape(3, -1, 16)[..., : tick.hashed]
        del tick.products
        need(degree.min() > 0 and len(np.unique(key)) == key.size, "two check sums have one weight")
        need((known == known[0, 0]).all(), "the weights on check sums differ in form")
        self.lasting |= {
            name
            for name, x in self.makers.items()
            if name not in self.lasting
            and (x[:1] and x[0]["op"] == "const" or self.once)
        }
        self.known = {}
        late = {name for name, x in self.makers.items() if x and self.made_at[id(x[0])] > self.committed[tick.u]}
        self.makers = defaultdict(list, {name: x for name, x in self.makers.items() if name in self.lasting or name in late})
        self.made_at = {id(x): self.made_at[id(x)] for made in self.makers.values() for x in made}

    def follow_offsets(self, line, x, view, mod, mul, div):
        """An entry of such a list reads one byte, and takes each number under its size with chance at least 1 / g (MACHINE.md, section 12)."""

        def entries(view):
            return (
                view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(line["dims"], sparse=True)))
            ).ravel()

        out, at = line["out"]["b"], entries(view)
        if (
            self.long and mod and "l" in view
        ):  # This lists no places: it finds u's entries, for a group on several cards.
            return need(out not in self.offsets, "offsets are overwritten")
        if mod:
            need(
                mul == 1 and not any([line["o"], *line["s"]]) and {*view, *line["out"]} <= {*"bos"},
                "offsets are cut in an unknown way",
            )
            g, none = mod if x.even and x.g % mod == 0 else x.g, np.zeros(self.buffers[out]["n"], int)
            y = self.offsets.setdefault(out, SimpleNamespace(toss=x.toss, byte=none - 1, size=none, g=g, even=False))
            need((y.toss, y.g) == (x.toss, g), "offsets are of two kinds")
            y.byte[entries(line["out"])], y.size[entries(line["out"])] = x.byte[at], np.minimum(x.size[at], mod)
            return
        tick, listed = self.ticks[-1], view.get("l", {"s": ()})
        need(not any(listed["s"]) and self.tossed[x.toss].time > self.committed[tick.u], "a draw comes before root E")
        shifts = [
            k * view.get("c", 0)
            + ("b" in listed and view["ls"] * self.lists[listed["b"]][listed.get("o", 0) + k * listed.get("c", 0)])
            for k in range(self.cards)
        ]
        need(
            shifts == [shifts[k - k % (self.cards // tick.sides)] for k in range(self.cards)]
            and len({*shifts}) == tick.sides,
            "each side needs one draw",
        )
        if not hasattr(tick, "draw"):
            tick.g, tick.draw, tick.toss, tick.times, tick.used = (
                x.g,
                self.tossed[x.toss],
                Mark("draw", x.toss, 0),
                inf,
                np.zeros(self.buffers[x.toss]["n"], np.int8),
            )
        need(tick.toss.name == x.toss and tick.g == x.g, "a tick has two draws")
        base = entries(line)
        for shift in {*shifts}:
            np.add.at(tick.used, x.byte[at + shift], 1)
            length = (base // mul + (size := x.size[at + shift])).max()
            groups, times = np.unique(((base % mul * length + base // mul) << 9) + size, return_counts=True)
            ends = (groups >> 9) + groups % 512
            need(
                (groups >> 9 == [0, *ends[:-1]]).all() and ends[-1] == mul * length, "the groups leave out some places"
            )
            tick.times = min(tick.times, times.min())
        need(tick.used.max() == 1, "two groups share a byte")
        self.longest[out] = mul * length - 1
        self.write({Mark("draw", out, 1)}, {"b": out}, n=inf)

    def gathered(self, inputs, out):
        """Notes a copy, if the inputs are a table of the latest tick and, for each side, a draw from all of its places."""
        for table in self.ticks and self.ticks[-1].places.keys() & inputs:
            tick, lists = self.ticks[-1], [name for name in inputs if self.buffers.get(name, {}).get("kind") == "list"]
            marks = set().union(*(self.read({"b": name}, n=inf) for name in lists))
            draws = [m for m in marks if m.kind == "draw" and self.longest.get(m.name) == tick.places[table] - 1]
            if len(draws) == (1 if tick.toss else tick.sides):
                tick.copies[table] = out, draws

    def on_call(self, line):
        """A call may make a fold, like a sum of the prover's. Its field outputs then depend on its field inputs."""
        need(self.from_masks.isdisjoint(line["bufs"].values()), "a call reads what is made of masks")
        if how := line["args"].get("parities"):
            self.codes[line["bufs"]["bits"]] = "".join(how["of"]), how["rows"]
            self.restored.add(how["of"][-1])
        if self.long and line["name"] == "unpark":
            self.first_name[line["bufs"]["out"]] = line["args"]["key"].removeprefix("parked ")
        if line["name"] == "exact_lay":
            self.restored.update(re.findall(r"\.(\d+)_\d+$", line["bufs"].get("table", "")))
        fields = {role: name for role, name in line["bufs"].items() if self.buffers[name]["kind"] == "field"}
        marks = set().union(
            *(self.read({"b": name}, n=inf) for role, name in fields.items() if role not in line["writes"])
        )
        for name in (name for role, name in fields.items() if role in line["writes"]):
            need(
                not any(name in fixed for fixed in (self.random, self.coins, self.committed)),
                "a call overwrites what is fixed",
            )
            self.write(marks, {"b": name}, n=inf)
        self.gathered(list(line["bufs"].values()), line["bufs"].get("out"))
