# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Exact rules: the drawn prime, its masks and ranges (spec/PROTOCOL.md, section 8)."""

from types import SimpleNamespace

from plan.audit.common import COINS, FRESH, LATE_PRIMES, Mark, need


class Exact:
    def on_prime(self, line):
        need(self.rounds[-1].time > self.hashed[self.ticks[-1].Y], "a prime comes before root A")
        self.rounds[-1].error += 10_000 // 125 / LATE_PRIMES + 2**-193
        self.primes[line["out"]] = SimpleNamespace(
            time=self.time, tag=line["tag"], tick=self.ticks[-1], closing=set(), carried=[]
        )
        self.distance += 2**-193

    def on_digitfold(self, line):
        if self.primes and "sums" not in line:
            next(reversed(self.primes.values())).carried.append(
                [(line[key]["b"], line[key].get("o", 0)) for key in "ab"]
            )

    def on_spell(self, line):
        marks = self.read(line["in"], n=line["n"]) | self.read(line["w"], n=128 // line["width"])
        if line["in"]["b"].startswith("phi."):
            marks.add(Mark("late phi", next(reversed(self.primes)), 0))
        if "prime" in line:
            marks.add(Mark("returned", (line["in"]["b"], line["in"].get("o", 0)), self.primes[line["prime"]].time))
        self.write(marks, line["out"], n=line["n"])

    def on_tobits(self, line):
        self.residue_bits[line["out"]] = self.read(line["in"], n=line["n"])

    def make_masks(self, line, source):
        """A sum takes each mask's bits modulo the prime, and a copy shares the masks."""
        table, out, dims = self.mask_bits.pop(source["b"]), line["out"], line["dims"]
        if line["op"] == "sum":
            need(
                dims[1] >= 352 and source["s"] == [dims[1], 1] and out["s"] == [1, 0],
                "a late mask has too few bits of its own",
            )
            self.mask_bits[out["b"]] = table
            self.distance += self.cards * dims[0] * 2.0 ** (126 - dims[1])
        else:
            need(self.buffers[out["b"]]["n"] == self.cards * self.buffers[source["b"]]["n"], "late masks repeat")
            self.random[out["b"]], self.holder[out["b"]] = "proof", table
            self.secrets.states[out["b"]] = self.secrets.blank(out["b"], FRESH)

    def follow_dense(self, line, tables):
        """A sum makes a dense claim's row values, and a copy lays them beside the table's others."""
        if line["op"] == "sum":
            self.dense_sums[line["out"]["b"]] = tables
        else:
            self.claims[line["out"]["b"]].append(
                (*self.span(line["out"], line["dims"]), tables[line["in"].get("o", 0)])
            )

    def check_ranges(self, sheet, weights):
        """Every word that a closing identity weighs is spelled by the bits of a later sheet."""
        closing = set().union(*(prime.closing for prime in self.primes.values()))
        for start, end in (span for span, marks in self.marks[weights].items() if marks & closing):
            last = max(self.coins[mark.name][1].time for mark in self.marks[weights][start, end] & closing)
            bits = [
                name
                for a, b, name in self.ranged[sheet]
                if a <= start and end <= b and self.committed.get(name, self.time) > last
            ]
            need(bits, "a closing identity has a word whose range isn't shown after it")
            self.late_sheets.add((sheet, bits[0]))
        if numbers := {span: marks for span, marks in sorted(self.marks[weights].items()) if marks & closing}:
            self.check_returns([*numbers.values()], [end - start for start, end in numbers])

    def check_returns(self, numbers, sizes):
        """Root B holds the carried numbers, then k and the carries. Each of the first returns under one later prime,
        where a coin of its own weighs it and a table that its a and b reach too."""
        *carried, of_k, of_carries = [
            [prime for prime in self.primes.values() if marks & prime.closing] for marks in numbers
        ]
        own = of_k[0]
        need(
            of_k == of_carries == [own] and len(carried) == len(own.carried),
            f"{own.tag}: root B doesn't hold one number for each carried claim",
        )
        for marks, primes, vectors, n in zip(numbers, carried, own.carried, sizes):
            need(len(primes) == 2 and primes[0] is own, f"{own.tag}: a carried number doesn't return exactly once")
            a, b = (self.reach[Mark("returned", vector, primes[1].time)] for vector in vectors)
            coins = [
                m
                for m in marks
                if m.kind == "rule" and m.time == primes[1].time and sum(m in other for other in numbers) == 1
            ]
            need(
                any(kind == "table" for coin in coins for kind, _ in a & b & self.reach[coin]),
                f"{own.tag}: a carried number returns without its claim",
            )
            need(
                n == sizes[-2] or any(m.kind == "vector" and m.time == primes[1].time for m in marks),
                f"{own.tag}: the cards' numbers return under one coin",
            )
            need(
                all(self.spent.setdefault(("return", coin), marks) is marks for coin in coins),
                f"{own.tag}: two ticks' numbers return under one coin",
            )
            for table in (
                x for coin in coins for x in a & b & self.reach[coin] if x[0] == "table"
            ):  # The number stands for it.
                self.weigh({m for m in marks if m.kind in COINS and m.time == own.time}, table)
        own.carried = []

    def check_late(self):
        for prime in self.primes.values():
            need(not prime.carried, f"{prime.tag}: a carried claim has no number")
            need(len(prime.closing) == 2, f"{prime.tag}: the late equation isn't closed under a coin and a point")
            for mark in prime.closing:
                sheets = [self.committed[name] for name, _ in self.late_sheets if ("sheet", name) in self.reach[mark]]
                need(
                    sheets and self.coins[mark.name][1].time > max(sheets) > prime.time,
                    f"{prime.tag}: the point comes before root B",
                )
                for table in (name for kind, name in self.reach[mark] if kind == "table"):
                    tick = self.tick_of[
                        table
                    ]  # The closing leans on its being bits, so nothing that shows this may have joined yet.
                    coins = [*tick.on_Z, *tick.on_G, *getattr(tick, "scales", ()), *tick.folds, tick.zeta, tick.draw]
                    need(
                        tick.on_Z and tick.on_G and min(x.time for x in coins) >= self.coins[mark.name][1].time,
                        f"{prime.tag}: that {table} is bits joins before the closing's point",
                    )
                    need(
                        tick is prime.tick
                        or table in self.hashed
                        or any(table == source for source, _ in self.codes.values()),
                        f"{prime.tag}: a claim reaches the loose planes of {table} ahead of its tick",
                    )
        for sheet, bits in self.late_sheets:
            need(
                bits in self.squared
                and self.rules_on(("sheet", sheet), ("sheet", bits), after=self.committed[bits], kind="vector"),
                f"{sheet} isn't held to its bits",
            )
