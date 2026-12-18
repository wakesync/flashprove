# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Sum-checks and their masked rounds (spec/PROTOCOL.md, section 3)."""

from collections import Counter
from math import ceil, log2, prod
from types import SimpleNamespace

from plan.audit.common import LATE_COINS, PRIME, Mark, need


class Sumchecks:
    def masked_rounds(self, line, k, degree, more, error=1):
        steep, last, mu = line.get("steep", degree), line.get("last", degree), [1] * ("masks" in line)
        need(line["op"] == "lanes" or line.keys().isdisjoint(["along", "told", "pads"]), "only lanes send slopes")
        if mu:
            need("maskw" in line, "masks lack their weights")
            sheet = self.holder.get(line["masks"]["b"])
            need(sheet in (self.hashed if "prime" in line else self.committed), "the masks aren't committed yet")
            need(("opened", sheet) not in self.spent, "the masks' sheet is being opened already")
            need(
                not self.tape or self.committed[sheet] > self.tape.x.time,
                "the closing has masks from before the hand-over",
            )
            (own, weights), late = (line[key]["b"] for key in ("masks", "maskw")), "prime" in line
            need(
                line["masks"].get("o") == line["maskw"].get("o")
                and (late or self.on_masks.get(own, weights) == weights),
                "the weights are other masks'",
            )
            self.on_masks[own] = weights
            self.secrets.for_rounds(line["masks"], k * degree + last + 6 * (steep - degree) + more)
        else:
            need(
                line["op"] == "sumcheck"
                and line.keys().isdisjoint(["maskw", "steep", "last", "prime", "fill", "fills"])
                and self.buffers[line["phi"]["b"]]["kind"] == "field",
                "only a plain sum-check over p may be bare",
            )
        if not self.tape:
            sizes = (
                mu
                + [(steep if a < 5 else degree) + line.get("along", 0) for a in range(k - 1)]
                + [last + line.get("along", 0)]
                + [more] * bool(more)
            )
            self.as_turns[len(self.heard) - 1] = [
                ("turns", line.get("fill", n), line["work"])
                for n in line.get("fills", sizes)
                for _ in range(ceil(n / line.get("fill", n)))
            ]
        for numerator in (
            mu
            + [steep + steep // 2 if a < 5 and steep > degree else degree + error for a in range(k - 1)]
            + [last + error]
            + [1] * bool(more)
        ):
            self.on_work(line, numerator / (LATE_COINS if "prime" in line else PRIME))

    def by_table(self, marks, public, z, low, high):
        [table] = {table for start, end, table in self.claims[z] if low <= start and end <= high}
        return [(table, marks)]

    def on_sumcheck(self, line):
        k, coefs, masked = line["rounds"], line["coef"].get("o", 0), 0
        degree, bare, self.summed = 1, "masks" not in line, self.time
        need(
            not bare or all(self.is_public(x, [d["n"] for d in s["dims"]]) for s in line["summands"] for x in s["in"]),
            "a bare sum-check reads more than the index, constants and coins",
        )
        need(
            not (bare and self.of_class) or self.of_class.rounds.get(line["r"]["b"]) == line["summands"],
            "a bare sum-check isn't the class's",
        )
        for summand in line["summands"]:
            dims, secrets = [d["n"] for d in summand["dims"]], [x for x in summand["in"] if x.get("secret")]
            public = [x for x in summand["in"] if not x.get("secret")]
            if any(x["b"].startswith("signs.") and x["b"] in self.committed for x in summand["in"]):
                form = [(x.get("pow", 1), x.keys() & {"l", "c"}) for x in public + secrets]
                need(
                    len(public) == 1
                    and form in ([(1, set()), (1, set())], [(1, set()), (2, set())])
                    and self.spent.setdefault(("signs", form[1][0]), summand) is summand,
                    "the signs have other summands",
                )
            hidden = secrets if sum(x.get("pow", 1) for x in secrets) > 1 else []
            counts, last = Counter(), 0
            if secrets[0]["b"].startswith("nothing."):  # It stands for what a model lacks.
                masked, coefs = masked + len(hidden), coefs + len(secrets)
                continue
            by_card = [x for x in summand["in"] if x.get("c") or self.buffers[x["b"]].get("each")]
            need(
                self.cards == 1 or not by_card or any(x in secrets for x in by_card),
                "only the weights depend on the card",
            )
            for x in summand["in"]:
                has = [
                    d["at"] + b
                    for d, s in zip(summand["dims"], x["s"])
                    if s
                    for b in range(d.get("bits", (d["n"] - 1).bit_length()))
                ]
                has += range(k - int(log2(self.cards)), k) if x in by_card else []
                counts.update(has * x.get("pow", 1))
                last += x.get("pow", 1) * (2 if x in hidden and not bare else k - 1 in has)
            counts[k - 1] = last + (counts[k - 1] == 0)
            degree, masked = max([degree, *(n for a, n in counts.items() if a < k - ("last" in line))]), masked + len(
                hidden
            )
            need(counts[k - 1] <= line.get("last", degree), "the last round has a higher degree")

            known = [i for i, x in enumerate(secrets) if x["b"] in self.open and self.read(x, dims)]
            for i in known:
                signs = f"/{coefs + i}/signs" * (secrets[i]["b"] in self.signs and not secrets[i].get("o"))
                mark = Mark("open", line["coef"]["b"] + signs, self.time)
                self.write({mark}, {"b": line["coef"]["b"], "o": coefs + i})
                self.on_signs |= {mark} if signs else set()
            places, coefs = [coefs + i for i in range(len(secrets)) if i not in known], coefs + len(secrets)
            public, secrets = public + [secrets[i] for i in known], [x for i, x in enumerate(secrets) if i not in known]
            if not secrets:
                continue
            if self.tape:
                public, secrets = self.taped(public, secrets, dims)
            square = sum(x.get("pow", 1) for x in secrets) > 1

            # The trail ends at committed words. Otherwise it goes on in the summand's coefficients.
            marks, name = set().union(*(self.read(x, dims) for x in public)), secrets[0]["b"]
            for tick, first, count in self.Z_words.get(name, ()):
                tick.on_Z |= self.read({"b": public[0]["b"], "o": first}, n=count)
            if self.primes and name.startswith("G."):
                self.ticks[-1].on_G |= marks
            if name in self.packs:
                self.weigh(marks, ("words", self.packs[name]))
                self.plain_terms[self.packs[name]].append((marks, self.read(secrets[0], dims)))
            elif name in self.virtual:
                self.virtual[name].append(
                    SimpleNamespace(
                        marks=marks,
                        at=secrets[0].get("o", 0),
                        masked={x["b"] for x in hidden if x in secrets},
                        time=self.time,
                    )
                )
            elif name in self.advised:
                self.weigh(marks | self.read(secrets[0], dims), ("weights", self.advised[name]))
                need(name in self.committed or not name.startswith("folds."), "folded rows aren't committed")
                if name.startswith(("folds.", "cells.")) and name in self.committed:
                    self.weigh(marks, ("sheet", name))
            elif name in self.committed and (not public or len({x["b"] for x in secrets}) == 1):
                need(public, "a sheet's weights depend on secrets")
                need(
                    not name.startswith("powers.")
                    or len({m.time for m in marks if m.name in self.own_coins and m.time > self.committed[name]}) == 3,
                    "Horner's rule has three parts",
                )
                if not public[0]["b"].startswith("pushed."):  # That sum reads only the cells.
                    self.spent["opened", name] = self.time
                self.weigh(marks, ("sheet", name))
                need(
                    not name.startswith("signs.")
                    or self.span(public[0], dims) == self.span(secrets[0], dims) == (0, prod(dims))
                    and self.cleared[public[0]["b"]] == 1,
                    "the signs' weights lie elsewhere",
                )
                if name.startswith("late numbers."):
                    self.check_ranges(name, public[0]["b"])
                self.squared |= {name} if square and marks else set()
                self.squares_on[name] += self.dense_joins.pop(public[0]["b"], []) * square
                self.sheet_of[public[0]["b"]] = name
                self.terms[name, 1 + square] = [
                    x for x in self.terms.pop(public[0]["b"], ()) if not square or self.area(x)[1] <= prod(dims)
                ]
                for x, key in ((x, key) for x in self.bounded for key in x.areas if key == (name, square)):
                    x.times[key] = self.joins[
                        public[0]["b"], (first := x.areas[key][0]), first + (n := x.areas[key][1]), n
                    ]
                    x.marks[key] = self.read({"b": public[0]["b"], "o": x.areas[key][0]}, n=x.areas[key][1])
                for start, end, table in self.claims[name]:
                    self.weigh(self.read({"b": public[0]["b"], "o": start}, n=end - start), ("table", table))
            elif self.claims.get(name) or name in self.readings:  # A table's row values aren't committed.
                z, z_dims = self.readings.get(name, (secrets[0], dims))
                (low, high), tick = self.span(z, z_dims), self.ticks[-1]
                self.weigh(marks, ("sheet", z["b"]))
                for table, own in self.by_table(marks, public, z["b"], low, high):
                    self.weigh(own - {tick.left.get(table)}, ("table", table))
            else:
                marks = marks.union(*(self.read(x, dims) for x in hidden))
                for Z in {m.name for m in marks if m.kind == "chain" and m.name not in self.spent}:
                    fixed = max(
                        (
                            self.committed.get(sheet, 0)
                            for sheet, (own, _) in self.subsets.items()
                            if own == self.levels[Z].Z
                        ),
                        default=0,
                    )
                    self.spent[Z] = times = [m.time for m in marks if m.name in self.coins]
                    need(len(times) == 2 and min(times) > fixed > 0, "subset sums are joined before they are committed")
                for i in places:
                    self.write(marks, {"b": line["coef"]["b"], "o": i})
        need(degree <= line.get("degree", degree), "a round has a higher degree")
        need(degree == line.get("degree", degree) or self.member, "only a model of a class has another's degree")
        folds = 1 + 2 * (
            line["tag"].split("/")[-1] in ("weights", "open", "index", "finish", "hand-over")
        )  # These may carry all stacks'.
        self.masked_rounds(line, k, line.get("degree", degree), masked, folds)
        self.write({Mark("vector", line["r"]["b"], self.time)}, line["r"], n=k)
