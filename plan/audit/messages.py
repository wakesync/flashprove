# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Coins, work, messages and checks, also those of clients (spec/PROTOCOL.md, sections 11 and 15)."""

import re
from functools import reduce
from math import ceil, inf
from types import SimpleNamespace

import numpy as np

from plan.audit.common import COINS, LATE_COINS, MOST_WORK, PRIME, SMALL, Mark, named, need, small, spots


class Messages:
    def take_strings(self, line):
        if (
            line["op"] in ("coins", "coinbits", "draw", "matrix", "open", "bitopen", "prime", "bytes")
            and "fixed" not in line
        ):
            reader, self.rounds[-1].read = line.get("stack", self.time), True
            need(
                self.spent.setdefault(("strings", self.rounds[-1].time, int(line["first"])), reader) == reader,
                "two lines read the same strings",
            )
            need(
                (first := int(line["first"])) >= min(2**32, self.rounds[-1].strings), "two lines read the same strings"
            )
            out, taken = (
                self.buffers.get(out if isinstance(out := line.get("out"), str) else None, {}),
                self.spent["runs", id(self.rounds[-1])],
            )
            share = {
                "bytes": 3 / 128 if "packed" in line else 1 / 32,
                "coinbits": 1 / 256 if out.get("kind") == "list" else 1 / 2,
            }.get(line["op"], 1)
            count = line.get("t") or ceil(out.get("n", 0) * share) * (self.cards if out.get("each") else 1)
            count = 209 * 2**14 if line["op"] == "prime" else count
            for d, S in ((d, line["slots"]) for d in line.get("dealings", ())):  # eight tries
                count += 2 * S + 10 * d["block"] * ceil((d["k"] + 1) * (S >> d["k"]) / d["block"])
            end = first + count
            need(
                all(end <= a or b <= first or (a, b) == (first, end) for a, b in taken),
                "two lines read the same strings",
            )
            taken.append((first, end))

    def on_work(self, line, error=0):
        need(line.get("work", line.get("bits")) <= MOST_WORK, "a round takes too much work")
        self.rounds.append(
            SimpleNamespace(
                bits=line.get("work", line.get("bits")),
                error=error,
                subsets={},
                joins=set(),
                positions=0,
                coins=PRIME,
                time=self.time,
                read=False,
                strings=0 if line.get("op") in ("work", "turns") else inf,
            )
        )  # that the line itself may read

    def on_turns(self, line):
        for _ in range(line["n"]):
            self.on_work(line)

    def on_coins(self, line):
        need(line["out"] not in self.coins, "a buffer is tossed twice")
        self.coins[line["out"]] = self.time, self.rounds[-1]
        self.toss_of[line["out"]] = self.rounds[-1]
        self.rounds[-1].error += 2**-127 * (self.buffers[line["out"]]["kind"] == "ext")
        if "prime" in line:  # What they weigh must be fixed before the prime.
            self.coins[line["out"]], self.rounds[-1].coins = (
                self.primes[line["prime"]].time,
                self.rounds[-1],
            ), LATE_COINS
        if self.buffers[line["out"]].get("each"):
            self.own_coins.add(line["out"])

    on_coinbits = on_coins

    def add_subsets(self, Z, *matrices):
        """A test counts as failed until the bits of its Z are laid."""
        for its_round in (self.tossed.get(name) or self.coins[name][1] for name in matrices):
            need(all(self.range.get(name, 256) == 256 for name in matrices), "packed bytes aren't bits")
            its_round.subsets[Z] = 1
            need(
                self.subsets.setdefault(Z, (Z, its_round))[1] is its_round,
                "a test's 0/1 matrices follow different works",
            )

    def follow_subsets(self, line):
        if line["in"]["b"] in self.subsets:
            self.subsets[line["out"]["b"]] = self.subsets[line["in"]["b"]]
            self.laid[self.subsets[line["in"]["b"]][0]] = line["out"].get("o", 0)
            self.subsets_at[line["out"]["b"], line["out"].get("o", 0)] = self.subsets[line["in"]["b"]]

    def on_subsets(self, line):
        need(line["bits"]["b"] in self.residue_bits, "these sums serve only residues")

    on_bitsum = on_subsets

    def on_binary(self, line):
        self.bit_areas.append((line["out"]["b"], line["out"].get("o", 0), line["n"] * line["width"]))
        self.ranged[line["in"]["b"]].append((*self.span(line["in"], n=line["n"]), line["out"]["b"]))
        self.widths[line["in"]["b"], line["in"].get("o", 0)] = line["out"]["b"], line["width"]
        if line["in"]["b"] in self.counts:
            self.counts = self.counts - {line["in"]["b"]} | {line["out"]["b"]}
            self.spent["degree"].append(line["n"] << line["width"])
        elif line["in"]["b"] in self.subsets:
            Z, its_round = self.subsets_at.get((line["in"]["b"], line["in"].get("o", 0)), self.subsets[line["in"]["b"]])
            (count, error, tick), first = self.tests[Z], line["in"].get("o", 0)
            if (first, line["n"]) != (self.laid[Z], count):
                return
            if self.primes and Z == self.ticks[-1].Z:
                self.Z_words[line["in"]["b"]].append((self.ticks[-1], first, count))
            its_round.subsets[Z], width = error, line["width"]
            self.spent["ring"] += [2 ** (width + 2)] * (not tick)
            self.spent["width", Z] = width + 2
            need(
                not tick or tick.e * 32 * self.cards // tick.sides * (2 ** (width + 3) + 1) ** 2 < PRIME,
                "a sum of x^2 - x can wrap",
            )
            self.bounded.append(
                SimpleNamespace(
                    areas={
                        (line["in"]["b"], False): (first, count),
                        (line["out"]["b"], True): (line["out"].get("o", 0), count * width),
                    },
                    marks={},
                    times={},
                    chain=bool(tick),
                )
            )

    def on_random(self, line):
        self.random[line["out"]] = line["key"].removesuffix("2")  # The second stack has keys of its own.
        self.second |= {line["out"]} if line["key"].endswith("2") else set()
        need(
            self.buffers[line["out"]]["kind"] != "planes" or line["key"] in ("proof", "master2"),
            "the signs have another key",
        )

    def on_send(self, line):
        name = line["in"]["b"]
        self.marks.pop(name, None)
        self.messages_in[name] = {name}
        if not self.secrets.hides(line):
            self.bare[mark := Mark("bare", name, self.time)] = line["n"] * (
                self.cards if self.buffers[name].get("each") else 1
            )
            return self.write({mark}, line["in"], n=line["n"])
        made = self.secrets.sums[name]
        need(
            name.startswith("shown.") or all(pad or self.from_masks.isdisjoint(named(x["in"])) for x, pad in made),
            "a message's values are made of masks",
        )
        if self.ticks and not hasattr(self.ticks[-1], "samples"):  # The last of these has the samples.
            self.ticks[-1].first = self.watched[name] = SimpleNamespace(
                view=line["in"], n=line["n"], time=self.time, made=made, pads=[x for x in made if x[1]], kept=True
            )

    def on_check(self, line):
        marks = self.read(line["in"], n=line["n"])
        need(
            line["n"] == self.buffers[line["in"]["b"]]["n"] or not (self.trees_in(marks) or marks & self.bare.keys()),
            "a fold is left out",
        )
        need(line["n"] == 2 or not marks & self.bare.keys(), "the equation is checked on one row")
        self.checks[line["who"].strip("p")].append(marks)
        self.tested(marks)
        need(
            all(
                "salt" in tree.line or self.cards * (sum(part["rows"] for part in tree.line["parts"]) - 3) >= 3
                for tree in self.trees_in(marks)
                if tree.columns in marks
            ),
            "a last commitment's column can be guessed",
        )
        if line["who"] == "c":
            need(marks and all(m.kind in (*COINS, "client") for m in marks), "a client's check has no coins")

    def on_layout(self, line):
        need(not self.coins, "the layout comes after coins")
        self.longest |= {line[key]: line["spans"] - 1 for key in ("out", "depth", "parent", "last") if key in line}

    def on_batch(self, line):
        self.batch = line
        need(not self.rounds, "the requests don't come first")
        self.stacks = line["stacks"]
        need("index" not in self.stacks[:-1], "the index isn't listed last")
        self.requests = line["count"]
        self.sealed = {x: x in line and self.sealing.get(line[x]["b"], line[x]["b"]) for x in ("masks", "verdicts")}

    def drawn(self, mark):
        """The line of the toss that a coin follows."""
        name = mark.name[0] if isinstance(mark.name, tuple) else mark.name
        return self.coins[name][1].time if name in self.coins else mark.time

    @property
    def compares_rows(self):
        """Whether it is a twin, which has nothing to tell."""
        return self.header.get("safeguard", "").startswith("root: ")

    def are_told(self, values):
        """Whether they come from messages that must join."""
        return (names := self.messages_in[values["b"]]) and all(("sent", name) in self.spent for name in names)

    def on_reveal(self, line):
        self.checks["reveal"].append(line)
        need(line["k"]["b"] in self.coins, "the bits' k isn't plain coins")
        need(self.buffers[line["values"]["b"]]["n"] == self.requests or self.compares_rows, "the bits lack values")
        need(
            self.are_told(line["values"]) and line["bits"] or self.compares_rows and not line["bits"],
            "no bits are heard",
        )
        self.round_of(self.read(line["k"])).error += 2 ** line["bits"] * self.requests / PRIME
        self.compares_rows or self.masks_precede("verdicts", self.round_of(self.read(line["k"])), 0, self.requests)

    def masks_precede(self, role, its_round, first=0, count=inf):
        """Those of these requests, which have equally many."""
        if count < inf and (name := self.sealed[role]):
            first, count = (x * self.buffers[name]["n"] // self.requests for x in (first, count))
        own = [(pool, at[(first <= at) & (at < first + count)]) for pool, at in self.pooled[self.sealed[role]]]
        need(
            own
            and all(self.committed[self.holder[pool]] < its_round.time for pool, at in own if len(at))
            and (count == inf or len(np.unique(np.concatenate([at for _, at in own]))) == count),
            "a client's mask is committed after its coins",
        )

    def round_of(self, marks):
        [its_round] = (r for time, r in self.coins.values() if time in {m.time for m in marks})
        return its_round

    def owe(self, line):
        self.write({mark := Mark("client", line["out"], 0)}, {"b": line["out"]})  # the value that it is told
        self.checks["owed"].append(mark)
        self.checks["clients"].append([])

    def on_input(self, line):
        need(self.header["name"] != "ints" or "chain" not in self.header.get("config", {}), "integers have no chain")
        need(line["first"] + line["count"] <= self.requests, "a request isn't fixed at the start")
        need(self.are_told(line["values"]), "a client's value isn't one that joins")
        if self.long and isinstance(line["w"], list):  # Each piece has the coins of its turn, and one for its card.
            for its_round in {id(r): r for r in (self.round_of(self.read(w, n=inf)) for w in line["w"])}.values():
                its_round.error += 42 * line["count"] * 12 / PRIME
                self.inputs.append(its_round)
                self.masks_precede("masks", its_round)
            self.write(set().union(*(self.read(w, n=inf) for w in line["w"])), {"b": line["out"]}, n=inf)
            return self.owe(line)
        self.write(marks := self.read(line["w"], n=inf), {"b": line["out"]}, n=inf)
        self.inputs.append(self.round_of(marks))
        self.masks_precede("masks", self.round_of(marks), line["first"], line["count"])
        self.owe(line)
        self.round_of(marks).error += (
            42 * line["count"] * (self.clients_degree(line) / PRIME)
        )  # A cheater wins if any one client accepts any class.

    def clients_degree(self, given):
        sixth = given["vocabulary"] > 2**16 * self.header["cards"]  # A card's tokens may then take a sixth coin.
        return (
            8 + sixth + 4 * ("spread" in self.header["config"])
        )  # The card then has a coin too, and the positions up to five.

    def degree(self, views):
        """That in the coins, of a product that apart() has passed."""

        def own(name):
            [x] = [None] if name in self.toss_of else self.own_sums[name]
            return 1 if not x else (x["n"] - 1).bit_length() if x["op"] == "eq" else self.degree(x["in"])

        return sum(own(x["b"]) for x in views)

    def check_client(self, given, *lines):
        """On random numbers, a client's checks must be those of spec/ENDS.md."""

        def at(view, dims):
            return view.get("o", 0) + sum(s * i for s, i in zip(view.get("s", [1]), np.indices(dims)))

        def numbers(name):
            return memory.setdefault(name, random.integers(q, size=self.buffers[name]["n"]))

        q, random, memory, made, found = SMALL, np.random.default_rng(), {}, {given["out"]}, []
        own = numbers(given["out"]).astype(object)
        for x in lines:
            need(x["op"] in ("sum", "check") and not any("l" in y for y in spots(x)), "a client has an unknown line")
            if x["op"] == "check":
                found += [*numbers(x["in"]["b"])[at(x["in"], [x["n"]])]]
                continue
            need(
                x["out"]["b"] in made or x["out"]["b"] not in memory and not x["add"], "a client changes common numbers"
            )
            term = reduce(
                lambda a, y: a * numbers(y["b"])[at(y, x["dims"])] % q, x["in"], np.full(x["dims"], small(x["scale"]))
            )
            out, places = numbers(x["out"]["b"]), at(x["out"], x["dims"])
            out[places] *= x["add"]
            np.add.at(out, places, term)
            out %= q
            made.add(x["out"]["b"])
        read = [y for x in lines if x["op"] == "sum" for y in x["in"] if y["b"] not in made]
        coins, weights = ({y["b"] for y in read if (y["b"] in self.coins) == kind} for kind in (True, False))
        need(len(coins) == len(weights) == 1, "a client's check has other weights")
        first = min(y.get("o", 0) for y in read if y["b"] in coins)
        both = {
            "in": [{"b": min(weights), "s": [1, 0]}, {"b": min(coins), "o": first, "s": [0, 1]}],
            "dims": [given["rows"], 7 + given.get("marked", 0)],
        }
        need(
            (on_tokens := self.own_sums[given["w"]["b"]])
            and all(self.apart(x["in"], x["dims"], False, self.own_sums) for x in (both, *on_tokens)),
            "a client's rows or tokens share weights",
        )
        need(
            self.degree(both["in"]) + max(self.degree(x["in"]) for x in on_tokens) <= self.clients_degree(given),
            "a client's value has a higher degree than is counted",
        )
        k, on_rows = numbers(*coins)[first:].astype(object), numbers(*weights).astype(object)
        rows, wanted = own[5:][: 5 * given["rows"]].reshape(-1, 5), []
        value = own[1] - own[0] + own[2:4] @ k[:2] + on_rows @ rows @ k[2:7]
        if question := re.search(r", question (\d+)", self.header.get("guards", "")):
            need(given.get("marked"), "a client doesn't check a piece's mark")
            lag = int(question[1]) + 1
            last = (rows[:-1, 2] * (1 - rows[1:, 2]))[: len(rows) - lag]
            wanted, value = [last.sum() - 1], value + k[7] * (1 + 2 * own[-1]) * (last @ on_rows[lag:])
        need(found == [x % q for x in (*wanted, value)], "a client checks something else")
