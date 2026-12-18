# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Extends plan/audit to programs with a run of the chain (spec/LONG.md).

The chain's tables are weighed by coins from before their roots, so each has its own conditions here.
It takes on trust the bounds D + C in the config, the constants hi, lo and phi, the list of tiles, which rows count as alive, the wiring of lines,
that the link speaks of the function's pairs, and that the function states all its bounding rules.
It pairs a layer's held tables with its passes by the order of their roots, and doesn't trace them.
A prescribed table that no weight on units reaches counts for the layer of its sources; that the link reads it only there, and only its outputs, is trusted.
Only with the function does it see that a stated rule is left out, or what a pass reads of later ones.
"""

import re
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import pairwise, product
from math import comb, inf, prod
from types import SimpleNamespace

import numpy as np

from plan.audit.common import COINS, PRIME, SMALL, Mark, factors, kept, need, small
from plan.audit.program import Audit

ORDER = 2**127 - 1


OF_A_RUN = (
    "pushes",
    "sums",
    "cells",
    "Y",
    "gathers",
    "counts_of",
    "U",
    "bases",
    "G_phi",
    "pool",
    "lifted",
    "bands",
    "readings_of_pairs",
)
SWITCHED = "count", "left", "right", "len", "pages", "dense"


@cache
def agreement(n, k):
    """The share of a folded tree's leaves on which at most 2^268 polynomials agree."""

    def degree(r):
        whole, total = 0, 0  # With D = whole x (k - 1) + rest, monomials = total + count x (rest + 1).
        for whole in range(2**12):
            count = comb(whole + 5, 5)
            total = (k - 1) * comb(whole + 5, 6)
            if total + count * (k - 1) > 12 * n * comb(r + 5, 6):
                return whole * (k - 1) + max(0, (12 * n * comb(r + 5, 6) - total) // count)
        return inf

    return min(degree(2**i) / (12 * 2**i * n) for i in range(9))


class LongAudit(Audit):
    def check_ends(self):
        super().check_ends()
        if self.turns:
            name, end = self.turns[max(self.turns)]
            need(
                len(self.totals) == 1 and all(x == name and first >= end for x, first in self.totals),
                "G and K lack coins of their own",
            )
            scores, [(name, first)] = (
                sorted((x for x in self.hashed if x.startswith("score.")), key=self.hashed.get),
                self.totals,
            )
            wanted = [
                *product([(name, first), (name, first + 1)], scores),
                *(
                    (coin, x)
                    for coins, x in zip(map(self.on_scores.get, sorted(self.turns)), scores, strict=True)
                    for coin in coins
                ),
            ]
            need(
                all(("table", x) in self.reach[Mark("rule", coin, self.coins[coin[0]][0])] for coin, x in wanted),
                "a turn's score words aren't told",
            )

    def check_client(self, given, *lines):
        """The same for a request in pieces (LONG.md, section 10), each with the coins of one turn and of one card."""
        if type(given["w"]) is not list:
            return super().check_client(given, *lines)
        q, random, memory = SMALL, np.random.default_rng(), {}
        numbers = lambda name: memory.setdefault(name, random.integers(q, size=self.buffers[name]["n"]))

        def at(view, dims):
            listed = view["ls"] * np.array(self.consts[view["l"]["b"]])[at(view["l"], dims)] if "l" in view else 0
            return view.get("o", 0) + listed + sum(s * i for s, i in zip(view.get("s", [1]), np.indices(dims)))

        *_, last, _ = lines
        (_, k, on_rows), size = last["in"], given["rows"] // (pieces := len(given["w"]))
        read = {y["b"] for x in lines if x["op"] == "sum" for y in x["in"]} - {
            given["out"],
            *(x["out"]["b"] for x in lines if x["op"] == "sum"),
        }
        [totals], closing = read & self.coins.keys(), read - self.coins.keys() - {k["b"], on_rows["b"]}
        made, found, own = {given["out"]}, [], numbers(given["out"]).astype(object)
        for x in [*(y for name in closing for y in self.for_clients[name]), *lines]:
            need(x["op"] in ("sum", "check"), "a client has an unknown line")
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
        turns = at(on_rows, last["dims"]).reshape(pieces, -1)[:, 0] // size
        words = numbers(k["b"]).astype(object).reshape(pieces, -1)
        weights = numbers(on_rows["b"]).astype(object).reshape(-1, size)[turns]
        first = min(y.get("o", 0) for x in lines if x["op"] == "sum" for y in x["in"] if y["b"] == totals)
        rows, wanted = own[5:][: 5 * given["rows"]].reshape(-1, 5), []
        value = own[1] - own[0] + own[2:4] @ numbers(totals)[first : first + 2].astype(object)
        value += sum(w @ x @ c[:5] for w, x, c in zip(weights, rows.reshape(pieces, size, 5), words))
        if question := re.search(r", question (\d+)", self.header.get("guards", "")):
            need(given.get("marked"), "a client doesn't check a piece's mark")
            lag = int(question[1]) + 1
            ends = (rows[:-1, 2] * (1 - rows[1:, 2]))[: len(rows) - lag]
            wanted, value = [ends.sum() - 1], value + (1 + 2 * own[-1]) * (
                ends @ (words[:, 5:6] * weights).ravel()[lag:]
            )
        need(found == [x % q for x in (*wanted, value)], "a client checks something else")
        config, i = self.header["config"], given["first"]
        parts, steps = config["length"] // config["positions"], config["positions"] // size
        slots = np.argsort(config["chunks"])[range(i * parts, (i + 1) * parts)]
        places = [
            (card, slot * steps + step)
            for card, slot in (divmod(x, config["slots"]) for x in slots)
            for step in range(steps)
        ]
        need(
            len(self.for_clients[k["b"]]) == pieces
            and len(self.for_clients[on_rows["b"]]) * size == self.buffers[on_rows["b"]]["n"],
            "a client's weights are written again",
        )
        for piece, ((card, turn), w) in enumerate(zip(places, given["w"], strict=True)):
            [word] = (x for x in self.for_clients[k["b"]] if x["out"].get("o", 0) == piece * words.shape[1])
            [copy] = (x for x in self.for_clients[on_rows["b"]] if x["out"].get("o", 0) == turn * size)
            [row] = self.for_clients[copy["in"]["b"]]
            (told, on_card, *more), n = word["in"], words.shape[1]
            need(
                turns[piece] == turn and word["dims"] == [n] and (word["scale"], row["scale"]) == (1, 1) and not more,
                "a piece has another turn's weights",
            )
            need(
                told["s"] == [1] and on_card == {"b": told["b"], "o": told.get("o", 0) + n + card, "s": [0]},
                "a piece lacks the coins of its words or card",
            )
            runs = sorted(
                (x.get("o", 0), row["dims"][x["s"].index(1)])
                for x in row["in"]
                if x["b"] == told["b"] and sorted(x["s"]) == [0] * (len(x["s"]) - 1) + [1]
            )
            need(
                len(runs) == len(row["in"]) == len({x["s"].index(1) for x in row["in"]}) == len(row["dims"])
                and prod(row["dims"]) == size
                and copy["in"].get("s") == [1] == copy["out"]["s"]
                and all(a + m <= b for (a, m), (b, _) in pairwise([(told.get("o", 0), n + self.cards), *runs])),
                "rows share their weights",
            )
            need(
                self.round_of(self.read(w, n=inf)) is self.toss_of[told["b"]], "a piece has the coins of several turns"
            )
            need(
                (on_tokens := self.own_sums[w["b"]])
                and all(self.apart(x["in"], x["dims"], False, self.own_sums) for x in on_tokens),
                "a client's tokens share weights",
            )
            on_words = [
                (a, b - a) for x in on_tokens for _, a, b in self.apart(x["in"], x["dims"], False, self.own_sums)[0]
            ]
            need(min(on_words)[0] >= sum(runs[-1]), "a client's rows and tokens share coins")
            need(
                2 + len(runs) + max(self.degree(x["in"]) for x in on_tokens) <= 12,
                "a client's value has a higher degree than is counted",
            )
            need(
                not (word["add"] or row["add"])
                and word["out"]["s"] == [1]
                and row["out"]["s"] == [prod(row["dims"][j + 1 :]) for j in range(len(row["dims"]))],
                "weights are laid differently",
            )
            need(
                self.turns.setdefault(turn, (told["b"], max(map(sum, on_words))))[0] == told["b"],
                "a turn has two tosses",
            )
            self.on_scores[turn] = [(told["b"], told.get("o", 0) + j) for j in (2, 3, 4)]
        tosses = [self.toss_of[name].time for _, (name, _) in sorted(self.turns.items())]
        need(all(a < b for a, b in pairwise(tosses)), "turns share a toss")
        self.round_of(self.read({"b": totals, "o": first, "s": [1]}, [2])).error += (
            42 * given["count"] * 2 / PRIME
        )  # G's and K's coins
        self.totals.add((totals, first))

    def __init__(self, *args):
        self.fold_trees, self.nets, self.descents, self.tops = (
            {},
            [],
            [],
            [],
        )  # trees; a net's draws; trees that wait for sum-checks
        self.covered, self.folds, self.switched, self.with_phi = (
            defaultdict(int),
            defaultdict(int),
            defaultdict(list),
            defaultdict(set),
        )
        self.consts, self.runs, self.by_place = {}, [], {}
        self.twos, self.logs, self.drawn_powers, self.inverses = set(), {}, set(), {}  # see follow_powers
        self.on_z, self.runs_left, self.on_runs = {}, {}, set()  # see follow_tables
        self.on_places, self.on_bits, self.weighed = (
            set(),
            {},
            set(),
        )  # a net's weights; those on the sums' bits; folded trees
        self.widths_of, self.quarters, self.lanes, self.sum_rows, self.rows_ruled, self.switched_rows = (
            defaultdict(list) for _ in range(6)
        )  # by table of sums
        self.multiplied = defaultdict(list)  # the parts of starts and Y that trees read
        self.for_clients = defaultdict(list)  # the verifier's sums and copies into weights, by their outputs
        self.turns, self.totals = {}, set()  # a turn's coins and the end of those on tokens; the coins of G and K
        self.on_scores = {}  # a turn's coins on its score words
        self.fitting = set()  # tables whose check sums all fit
        self.born, self.earliest, self.ruling = (
            {},
            {},
            {},
        )  # a fold's weights -> their prime -> its first coin; c -> the prime of its rule on a table of keys
        self.layer_at = {}  # weights on units -> the layer of each entry
        self.writers, self.due = Counter(), {}  # how many of the verifier's lines write a buffer, and may
        self.untaken = {}  # the coefficients of terms that sum-checks leave, until they are read
        self.on_M = {}  # the bits of T^n c_b, and their weights -> the buffer of these
        self.begin_run()
        super().__init__(*args)

    def begin_run(self):
        self.pushes, self.sums, self.cells, self.Y, self.gathers, self.counts_of = (
            [],
            {},
            set(),
            {},
            {},
            {},
        )  # sums: by table, its net
        self.U = self.bases = self.G_phi = self.pool = None
        self.lifted, self.bands, self.on_layer = 0, [], None  # bands: each fold's layer and its a
        self.readings_of_pairs = {}  # T^n c_b -> whether it reads elements

    def end_run(self):
        self.runs.append({key: getattr(self, key) for key in OF_A_RUN})

    def guard(self, line):
        super().guard(line)
        keys = (
            {"sumcheck": ("r", "coef", "maskw"), "send": ["in"]}.get(line["op"], ["out"])
            if "v" in line.get("who", "")
            else ()
        )
        self.writers.update(x["b"] if isinstance(x, dict) else str(x) for key in keys if (x := line.get(key)))
        for x in ([line["in"]] if line["op"] == "copy" else factors(line)) if keys else ():
            self.untaken.get(x["b"], set()).difference_update(
                range(*self.span(x, line.get("dims", ()))) if x["b"] in self.untaken else ()
            )

    def in_G(self, spot):
        return self.buffers[spot["b"]]["kind"] == "g127"

    def read(self, view, dims=(), n=1):
        """The rounds' coins lie in many short runs, which are looked up by their place."""
        name, (start, end) = view["b"], self.span(view, dims, n)
        if name in self.on_places and "s" in view and "v" in self.line["who"]:
            need(
                "l" not in view and len(np.unique(self.entries(view, dims) % self.buffers[name]["n"])) == self.page,
                "places share a line",
            )
        if name in self.layer_at and len(layers := {*self.layer_at[name][self.entries(view, dims)].tolist()}) == 1:
            return super().read(view, dims, n) | {Mark("layer", *layers, 0)}
        if name not in self.by_place or end - start > 4 or "l" in view:
            return super().read(view, dims, n)
        return set().union(*(self.by_place[name].get(i, ()) for i in range(start, end)))

    def write(self, marks, view, dims=(), n=1):
        super().write(marks, view, dims, n)
        if view["b"].startswith(("t.", "z.")) and view["b"] in self.by_place and marks:
            for i in range(*self.span(view, dims, n)):
                self.by_place[view["b"]].setdefault(i, set()).update(marks)

    def entries(self, view, dims):
        """Those that a view names on all cards. A spot or a list may name all."""
        if "s" not in view or "l" in view or len(dims) != len(view["s"]):
            return slice(None)
        return self.secrets.entries(view, [n if s else 1 for n, s in zip(dims, view["s"])], self.cards)

    def follow_layers(self, line):
        """The weights on units are the first factor of those on the rows of S'. A line may lay them anew."""
        out, views = line["out"], [line["in"]] if line["op"] == "copy" else line["in"]
        if (
            len(self.sums) == 2
            and line["tag"].split("/")[-1] == "ends"
            and len(views) == 3
            and line["scale"] == -1
            and out["b"].startswith("weights.")
        ):
            self.layer_at.setdefault(
                views[0]["b"], np.resize(self.layers, self.cards * self.buffers[views[0]["b"]]["n"])
            )
        for x in (
            x
            for x in views
            if x["b"] in self.layer_at
            and "l" not in x
            and "l" not in out
            and [*map(bool, x["s"])] == [*map(bool, out["s"])]
        ):
            laid = self.layer_at.setdefault(out["b"], self.secrets.blank(out["b"], -1).ravel())
            laid[self.entries(out, line["dims"])] = self.layer_at[x["b"]][self.entries(x, line["dims"])]

    def everything(self, *spots):
        return set().union(*(self.read(x, n=inf) for x in spots))

    # Arithmetic

    def on_power(self, line):
        marks = self.read(line["base"], line["dims"]) | self.read(line["in"], line["dims"])
        if (out := line["out"]["b"]).startswith("z.") and out not in self.by_place:
            need(not any(self.marks[out].values()), "the rounds' coins don't start afresh")
            self.by_place[out] = {}
        self.write(marks, line["out"], line["dims"])
        if "v" in line["who"]:
            self.follow_powers(line)
            self.follow_tables(line)
        if line["out"]["b"].startswith("Y."):
            self.Y.setdefault(line["out"]["b"], line["in"]["b"])
            self.restored.add(line["out"]["b"].rpartition(".")[2])

    def follow_powers(self, line):
        """T and T^(2^64), their powers by exponents, and the inverses in a power rule."""
        out, base, x, dims = line["out"], line["base"], line["in"], line["dims"]
        data = self.consts.get(x["b"])
        if (self.consts.get(base["b"]), data, dims, x.get("s")) == ([2], [1, 2**64], [2], [1]):
            self.twos.add(out["b"])
            self.due[out["b"]] = 1
        if n := self.logs.pop((x["b"], x.get("o", 0)), None):
            strides = [s[n == 1 :] for s in ([n, 2], [1, 0], [0, 1], [2, 1])]
            need(
                base["b"] in self.twos
                and "o" not in base
                and [dims, out["s"], base["s"], x["s"]] == strides
                and 2 * out.get("o", 0) == x.get("o", 0),
                "exponents aren't read whole",
            )
            self.drawn_powers.add(out["b"])
            self.z = out["b"]
            if not self.pushes:
                need(n == self.buffers[out["b"]]["n"], "a base isn't drawn")
                self.ys = out["b"]
        else:
            need(out["b"] not in self.drawn_powers, "bases or the rounds' coins are overwritten")
        if data == [ORDER - 2**b for b in range(len(data or ()))] and len(dims) == 2:
            own = base["b"] in (self.twos if self.pushes else [self.ys]) and dims == [
                self.buffers[base["b"]]["n"],
                len(data),
            ]
            self.inverses |= (
                {out["b"]: dims}
                if own
                and (out["s"], base, x) == ([dims[1], 1], {"b": base["b"], "s": [1, 0]}, {"b": x["b"], "s": [0, 1]})
                else {}
            )
            self.due[out["b"]] = 1

    def degrees(self, view, card, index):
        """A product of the rounds' coins, at these indices: for each entry of z, its exponents."""

        def at(x, index):
            listed = x["ls"] * np.array(self.consts[x["l"]["b"]])[at(x["l"], index)] if "l" in x else 0
            return x.get("o", 0) + x.get("c", 0) * card + listed + sum(s * i for s, i in zip(x["s"], index))

        entries, found = at(view, index), Counter()
        need("l" not in view or not view["l"]["s"][0] and "l" not in view["l"], "a list picks the round")
        if view["b"].startswith("z."):
            [entry] = np.unique(entries).tolist()
            need(view["b"] == self.z, "a factor reads another run's coins")
            return {entry: 1}
        need(
            view["b"] in self.on_z or all(m.kind != "t" for m in self.everything(view)),
            "a factor reads the rounds' coins in another way",
        )
        if line := self.on_z.get(view["b"]):
            dims = line["dims"]
            need(
                line["out"] == {"b": view["b"], "s": [prod(dims[d + 1 :]) for d in range(len(dims))]}
                and line.get("scale", 1) == 1
                and not line.get("add"),
                "a factor isn't a product",
            )
            inner = np.unravel_index(entries, dims)
            need(
                (inner[0] == index[0]).all()
                and (line["op"] == "sum" or not line["in"]["s"][0] and "l" not in line["in"]),
                "the rounds' factors differ in form",
            )
            for x in line["in"] if line["op"] == "sum" else [line["base"]]:
                for entry, exponents in self.degrees(x, card, inner).items():
                    found[entry] += exponents * (
                        1 if line["op"] == "sum" else np.array(self.consts[line["in"]["b"]])[at(line["in"], inner)]
                    )
        return found

    def check_factors(self, line, i):
        """Each entry of a round's table gains 1, and a product z^x z'^c of its own times coins of the row's earlier pushes."""
        bounds, trees = self.header["config"]["chain"], self.pushes[i :: len(self.header["config"]["chain"])]
        count, self.runs_left[line["coef"]["b"]] = trees[0].line["count"], {}
        for m in {0, 1 % len(trees), len(trees) - 1}:
            own, gains, x, c = (
                2 * (m * len(bounds) + i),
                np.zeros((2, self.cards, count), int),
                *np.zeros((2, self.cards, count), int),
            )
            for j, summand in enumerate(line["summands"]):
                (*public, h), dims = summand["in"], [d["n"] for d in summand["dims"]]
                card, *index = np.indices([self.cards, *dims[1:]])
                need(
                    h["b"] == trees[0].line["in"]["b"]
                    and h["s"][0] == count
                    and dims[0] == len(trees)
                    and not any(y["secret"] or y["pow"] > 1 for y in public),
                    "a table is read with other rounds",
                )
                np.add.at(
                    gains[+bool(public)],
                    places := (card, h.get("o", 0) + sum(s * k for s, k in zip(h["s"][1:], index))),
                    1,
                )
                found = Counter()
                for y in public:
                    for entry, exponents in self.degrees(y, card, [m + 0 * card, *index]).items():
                        found[entry] += exponents
                need(
                    all(own - 2 * i <= entry <= own + (trees[m].coins > 1) for entry in found),
                    "a factor reads another round's coin",
                )
                if public:
                    x[places], c[places] = found[own], found[own + 1]
                self.runs_left[line["coef"]["b"]][line["coef"].get("o", 0) + j] = (
                    h.get("o", 0) // 64,
                    prod(dims[1:-1]),
                    {"b": line["r"]["b"], "o": line["r"].get("o", 0) + 6},
                )
            need(
                (gains == 1).all() and len(np.unique(x * (c.max() + 1) + c)) == x.size,
                "some entries lack a factor of their own",
            )
            need(x.min() >= 1 and x.max() + c.max() < bounds[i], "an entry's factor doesn't read its round's coin")
        self.lifted += 1

    def follow_tables(self, line):
        """Lines that make the factors, and those that lay the weights on a table after its sum-check."""
        views, out, dims = [line["base"]] if line["op"] == "power" else factors(line), line["out"], line["dims"]
        if self.in_G(out) and any(x["b"].startswith("z.") or x["b"] in self.on_z for x in views):
            need(self.on_z.setdefault(out["b"], line) is line, "a factor is written twice")
        if (
            views
            and (left := self.runs_left.get(views[0]["b"]))
            and out["b"].startswith("weights.")
            and (found := left.pop(views[0].get("o", 0), None))
        ):
            (first, runs, point), made = found, self.makers[views[1]["b"]]
            need(
                (out.get("o", 0), dims) == (first, [runs])
                and (runs == 1 or views[1]["s"] == [1] == out["s"] and [x.get("r") for x in made] == [point]),
                "a table's runs have other weights",
            )
            self.on_runs.add(out["b"])
        elif views and views[0]["b"] in self.on_runs:
            runs = self.buffers[views[0]["b"]]["n"]
            need(
                [dims, views[0]["s"], out["s"]] == [s[runs == 1 :] for s in ([runs, 64], [1, 0], [64, 1])],
                "a table's runs have other weights",
            )
            self.on_runs.add(out["b"])

    def follow_net(self, line):
        """The verifier's lists and weights follow section 4. Those of lines are taken on trust."""
        net, out, dims = self.nets[-1], line["out"], line["dims"]
        views = [x["view"] for x in line["in"]] if line["op"] == "index" else factors(line)
        if not net.shifts or not views:
            return
        q, dense = net.shifts.q, [prod(dims[d + 1 :]) for d in range(len(dims))]
        if line["op"] == "index" and views[0]["b"] in (net.shifts.name, net.moved):
            first = views[0]["b"] == net.shifts.name
            need(
                dims[2:] == [q - 1]
                and dims[0] * dims[1] == net.shifts.count
                and out == {"b": out["b"], "s": dense}
                and (line["o"], line["s"]) == (0, [0, 0, +first])
                and line["in"]
                == [
                    {
                        "view": {"b": views[0]["b"], "s": [dims[1], 1, 0] if first else dense},
                        "div": 1,
                        "mod": q,
                        "mul": 1,
                    }
                ],
                "a row lacks a shift of its own",
            )
            net.moved, net.bucket, net.shape = (out["b"], None, dims) if first else (None, out["b"], dims)
            self.due[out["b"]] = 1
        for x in (x for x in views if x.get("l", {}).get("b") in self.net_lists()):
            self.due[out["b"]] = 1
            net.reads[x["l"]["b"]] += 1
            if x["l"]["b"] == net.picks:
                need(
                    len(dims) == 3
                    and dims[:2] == [q, net.shape[0]]
                    and x["l"] == {"b": net.picks, "s": dense}
                    and (self.consts.get(x["b"]), x["s"], x["ls"]) == ([0, 1], [0, 0, 0], 1)
                    and "o" not in x
                    and [y["s"] for y in (out, *views) if y is not x]
                    == [[1, q, 0], [0, dims[2], 1], [1, 0, 0]][: len(views)],
                    "an item lacks its own bits",
                )
                net.wired.add((net.shape[0], dims[2]))
                if not self.in_G(out):
                    found = self.apart([views[0] | {"s": [1]}], [dims[1] * dims[2]], False)
                    need(
                        found
                        and found[1]
                        and all(self.toss_of[name].time > self.hashed[[*self.sums][-1]] for name, *_ in found[0]),
                        "items share a coin, or have old ones",
                    )
                    need(
                        all(
                            x[0] != y[0] or x[2] <= y[1] or y[2] <= x[1]
                            for x, y in product(found[0], self.spent["rows"])
                        ),
                        "items and rows share a coin",
                    )
            else:
                need(
                    x["l"] == {"b": net.bucket, "s": dense}
                    and dims == net.shape
                    and (x["s"], x["ls"], out["s"]) == ([q, 0, 0], 1, [0, q - 1, 1])
                    and "o" not in x
                    and [y["s"] for y in views[1:]] in ([], [[0, 1, 0]]),
                    "lines fall in other buckets",
                )
                self.on_places.update([out["b"]] * (not net.lines))

    def net_lists(self):
        return {name for net in self.nets for name in (net.picks, net.moved, net.bucket)} - {None}

    def follow_bits(self, line):
        """An entry's bits from B on weigh 0, in the rule modulo p and in the power rule, and all rows of S meet both."""
        views, out, dims = [line["in"]] if line["op"] == "copy" else line["in"], line["out"], line["dims"]
        table = [*self.sums][-1]
        if line["op"] == "copy" and views[0]["b"] in self.inverses or not views and out["b"] in self.inverses:  # plus 1
            need(
                dims == self.inverses[(views or [out])[0]["b"]]
                and all(x == {"b": x["b"], "s": [dims[1], 1]} for x in (out, *views)),
                "a power rule weighs other bits",
            )
            self.inverses[out["b"]], self.due[out["b"]] = dims, 2
        elif len(views) == 2 and views[1]["b"] in self.inverses and "v" in line["who"]:
            need(
                dims == self.inverses[views[1]["b"]]
                and [x.get("o", 0) for x in (out, *views)] == [0, self.nets[-1].shifts.q, 0]
                and [x["s"] for x in (out, *views)] == [[128, 1], [dims[1], 1], [dims[1], 1]],
                "a power rule weighs other bits",
            )
            self.widths_of[table].append(dims[1])
            self.on_bits[out["b"]], self.due[out["b"]] = dims[0], 2
            self.rows_ruled[table][-1] *= dims[0]
        elif dims == [128, 128] and self.in_G(out) and "v" in line["who"]:  # T^n c_b
            twos, made = [2**n for n in range(127)] + [0], self.makers[views[1]["b"]]
            need(
                [x["s"] for x in (out, *views)] == [[128, 1], [1, 0], [0, 1]]
                and self.consts.get(views[0]["b"]) == twos
                and not any("o" in x for x in views)
                and (
                    self.consts.get(views[1]["b"]) == twos
                    or [(x.get("r"), x.get("n")) for x in made] == [(self.on_bit, 128)]
                ),
                "the switch weighs other bits",
            )
            self.readings_of_pairs[out["b"]], self.due[out["b"]] = views[1]["b"] in self.consts, 1
        elif (
            len(views) == 3
            and views[0]["b"].startswith("coef.")
            and dims[-1] == 4 == len(quarters := self.consts.get(views[2]["b"], ()))
            and "v" in line["who"]
            and line["tag"].split("/")[-1] in ("sums", "ends")
        ):
            self.quarters[table].append(quarters)
            self.write({Mark("quarters", (table, len(self.quarters[table])), 0)}, out, dims)
        elif (
            line.get("scale") == -1
            and out["b"].startswith("weights.")
            and line["tag"].split("/")[-1] in ("sums", "ends")
            and self.buffers[out["b"]].get("each")
            and not self.quarters[table]
        ):
            self.sum_rows[table].append(self.span(out, dims))
            if self.pushes:  # coins on card and unit, half and page
                found = self.apart(views, dims, True)
                need(
                    found and found[1] and all(self.toss_of[name].time > self.hashed[table] for name, *_ in found[0]),
                    "rows of S' share a coin, or have old ones",
                )
                self.spent["rows"] += found[0]
                (start, end), used = self.span(views[2], dims), self.spent["pages", table]
                need(
                    all(
                        (b <= start or end <= a)
                        and names == [(x["b"], x.get("o", 0) * (x is not views[2])) for x in views]
                        for a, b, names in used
                    ),
                    "two lots share the coins of their pages",
                )
                used.append((start, end, [(x["b"], x.get("o", 0) * (x is not views[2])) for x in views]))

    def on_const(self, line):
        super().on_const(line)
        self.consts[line["out"]], self.due[line["out"]] = list(map(int, line["data"])), "v" in line["who"]
        need(
            self.buffers[line["out"]]["kind"] != "g127" or all(0 <= x <= ORDER for x in self.consts[line["out"]]),
            "a constant isn't in G",
        )

    def on_index(self, line):
        steps = sorted((s, n) for s, n in zip(line["out"]["s"], line["dims"]) if n > 1)
        apart = "l" not in line["out"] and all(
            s > sum(r * (n - 1) for r, n in steps[:i]) for i, (s, _) in enumerate(steps)
        )
        need(apart or "v" not in line["who"], "a list's entry is written twice")
        if self.nets and "v" in line["who"]:
            self.follow_net(line)
        super().on_index(line)

    def on_sums(self, line):
        super().on_sums(line)
        matrices = self.ticks[-1].matrices
        fit = all(half - 2 > len(matrices) * most for half, most in map(self.room.get, matrices))
        self.fitting.update(t["planes"]["b"] for t in line["tables"] if fit)

    def on_call(self, line):
        super().on_call(line)
        if (out := line["bufs"].get("out", "")).startswith("Y.") and "e" in line[
            "bufs"
        ]:  # A function may make it its own way.
            self.Y.setdefault(out, line["bufs"]["e"])
            self.restored.add(out.rpartition(".")[2])
        if line["name"] == "park":  # It comes back under other names.
            self.restored.add(line["bufs"]["in"].rpartition(".")[2])

    def on_zero(self, line):
        need(line["out"] not in self.by_place, "the rounds' coins are overwritten")
        super().on_zero(line)
        if line["out"].startswith("phi.") and self.in_G({"b": line["out"]}):
            need(not self.G_phi, "a run has one equation in G")
            self.G_phi = line["out"]
            self.with_phi[self.G_phi] = set()

    def on_copy(self, line):
        if self.buffers[line["out"]["b"]]["kind"] != "planes" or not line["out"]["b"].startswith("piece."):
            super().on_copy(line)

    def on_recast(self, line):
        if line["out"]["b"].startswith("bucket sums."):
            self.sums[line["out"]["b"]] = self.nets[-1]

    def on_tobits(self, line):
        super().on_tobits(line)
        if "v" in line["who"]:
            marks = self.read(line["in"], n=line["n"]) | (
                {Mark("G phi", line["in"]["b"], self.time)} if line["in"]["b"] in self.with_phi else set()
            )
            self.write(marks, {"b": line["out"]}, n=inf)
            if line["in"]["b"] in self.readings_of_pairs and self.span(line["in"], n=line["n"]) == (0, 128 * 128) == (
                0,
                line["n"] * self.cards,
            ):
                self.on_M[line["out"]], self.due[line["out"]] = line["in"]["b"], 1

    def on_bitweights(self, line):
        super().on_bitweights(line)
        if (
            line["bits"]["b"] in self.on_M
            and line["n"] * self.cards == 128 * 128
            and all(line[key].keys() == {"b"} for key in ("out", "bits", "w"))
        ):
            self.on_M[line["out"]["b"]], self.due[line["out"]["b"]] = (self.on_M[line["bits"]["b"]], line["w"]["b"]), 1

    def on_sum(self, line):
        if "v" in line["who"] and ("/head" in line["tag"] or line["out"]["b"] in self.for_clients):
            self.for_clients[line["out"]["b"]].append(line)
        if (
            line["op"] == "sum"
            and "prime" not in line
            and any(x["b"].startswith("fold.") and self.buffers[x["b"]]["kind"] == "int" for x in line["in"])
        ):
            self.folds[next(reversed(self.primes))] += 2
        if self.primes:
            self.born.setdefault(line["out"]["b"], next(reversed(self.primes)))
        if line["tag"].endswith("/late/keys") and [x["b"].split(".")[0] for x in (line["out"], *factors(line))] == [
            "weights",
            "coef",
            "spelled",
        ]:
            [a] = (m.name for m in self.read(line["in"][1], line["dims"]))
            self.bands.append((line["out"].get("o", 0), a))
        need(line["out"]["b"] not in self.drawn_powers | self.twos, "bases or the rounds' coins are overwritten")
        if self.sums and line["op"] != "index":
            self.follow_bits(line)
        if self.nets and line["op"] == "sum" and "v" in line["who"]:
            self.follow_net(line)
            self.follow_tables(line)
        super().on_sum(line)
        if line["op"] != "index":
            self.follow_layers(line)
        if (
            self.pages
            and line["op"] == "sum"
            and len(line["in"]) == 2
            and {*(kinds := self.consts.get(line["in"][1]["b"], [2]))} <= {0, 1}
        ):
            self.write(
                self.read(line["out"], line["dims"]) | {Mark("chunks", tuple(kinds), 0)}, line["out"], line["dims"]
            )

    def on_check(self, line):
        marks = self.read(line["in"], n=line["n"])
        super().on_check(line)
        for page in (page for page in self.pages[-2:] if page.S in marks and "v" in line["who"]):
            page.checked = marks

    def check_page(self, page):
        """The run's page is hashed long after its closing, so each residue must have one value."""
        super().check_page(page)
        chunk = 32 * (64 if self.header["toy"] else 1024)
        kinds = tuple(
            int(bool(s.width)) for name, s in page.sections.items() for _ in range(self.buffers[name]["n"] // chunk)
        )
        need(
            not page.S or any({Mark("form", "range", 0), Mark("chunks", kinds, 0)} <= x for x in self.on_forms),
            f"{page.table}: a section has no range",
        )

    def on_spell(self, line):
        """A fold's weights are numbers when they return. check_held tests their coins, layer by layer."""
        if self.gathers and line["tag"].endswith("/late/folds"):
            self.end_run()
            self.begin_run()
        if "prime" in line and (
            line["tag"].endswith(("/late/folds", "/late/keys")) or line["in"]["b"].startswith("on features.")
        ):
            name, prime = line["in"]["b"], self.born[line["in"]["b"]]
            self.earliest[prime] = min(
                self.earliest.get(prime, self.primes[prime].time),
                *(m.time for m in self.everything(line["in"]) if m.kind in COINS),
            )
            marks = {Mark("returned", name, 0)}
            if not line["tag"].endswith(("/late/folds", "/late/keys")):
                marks.add(Mark("ruling", name, 0))
                self.ruling[name] = self.primes[line["prime"]].time
            return self.write(marks, line["out"], n=line["n"])
        super().on_spell(line)

    def on_eq(self, line):
        super().on_eq(line)
        if line["op"] == "eq" and (line["r"], line["n"]) == self.on_layer:
            self.layer_at[line["out"]["b"]] = self.layers

    def on_spread(self, line):
        super().on_spread(line)
        if line["in"]["b"].startswith("U."):
            self.U, self.page = line["out"]["b"], self.buffers[line["in"]["b"]]["n"]
            self.marks[self.U].pop(self.span(line["out"], n=line["n"]), None)

    def on_subsets(self, line):
        super().on_subsets(line)
        if "units" in self.buffers[name := line["in"]["b"]]:
            self.cells.add(name)
            self.weigh(self.residue_bits[line["left"]["b"]] | self.residue_bits[line["bits"]["b"]], ("cells", "u"))

    def on_bitsum(self, line):
        if line["out"]["b"].startswith("counts."):
            self.counts_of[line["bits"]["b"]] = line["in"]["b"]
        else:
            super().on_bitsum(line)

    # Coins

    def on_coins(self, line):
        if (
            "prime" in line
            and self.pages[-2:-1]
            and (last := self.pages[-1]).S
            and not self.pages[-2].S
            and self.pages[-2].prime == last.prime
        ):
            self.pages[-2:] = last, self.pages[-2]  # A tick's second page is tested after its first.
        super().on_coins(line)
        if self.in_G({"b": line["out"]}):
            need(self.bases and self.rounds[-1].time > self.bases.time, "the bases share a toss")
            self.rounds[-1].coins = min(self.rounds[-1].coins, ORDER)

    def on_coinbits(self, line):
        super().on_coins(line)
        if self.nets and not self.nets[-1].picks and self.nets[-1].shifts:
            net, self.nets[-1].picks = self.nets[-1], line["out"]
            need(net.shifts.round is self.rounds[-1], "a net's picks don't follow its work")

    def take_strings(self, line):
        if line["op"] == "foldweigh":
            line = line | {"t": 16 * self.fold_trees[line["trees"][0]].beside["t"] + 7 + len(line["trees"])}
        line = line | {"t": line["n"]} if line["op"] == "exponents" else line
        super().take_strings(
            line | {"op": "coins"} if line["op"] in ("order", "exponents", "foldopen", "foldweigh") else line
        )

    def on_order(self, line):
        need(self.header["toy"] or self.buffers[line["out"]]["n"] == 23**4, "the lemma counts lines modulo 23")
        self.rounds[-1].error += 2**-101.4
        self.nets.append(
            SimpleNamespace(
                time=self.rounds[-1].time,
                shifts=None,
                picks=None,
                moved=None,
                bucket=None,
                wired=set(),
                reads=Counter(),
                lines=True,
            )
        )
        self.longest[line["out"]], self.due[line["out"]] = self.buffers[line["out"]]["n"] - 1, 1
        self.write({Mark("net", len(self.nets) - 1, 0)}, {"b": line["out"]}, n=inf)

    def on_draw(self, line):
        need("draw" not in line["tag"].split("/"), "a tick's draw is a list")
        if not self.nets or self.nets[-1].shifts:
            self.nets.append(
                SimpleNamespace(
                    time=self.rounds[-1].time,
                    shifts=None,
                    picks=None,
                    moved=None,
                    bucket=None,
                    wired=set(),
                    reads=Counter(),
                    lines=False,
                )
            )
        count = self.buffers[line["out"]]["n"]
        self.nets[-1].shifts = SimpleNamespace(
            name=line["out"], round=self.rounds[-1], count=count, q=line["n"] // count
        )
        need(
            line["n"] % count == 0 and all(line["n"] // count % d for d in range(2, line["n"] // count)),
            "the number of buckets isn't prime",
        )
        self.longest[line["out"]], self.due[line["out"]] = line["n"] - 1, 1
        self.write({Mark("net", len(self.nets) - 1, 0)}, {"b": line["out"]}, n=inf)

    def on_exponents(self, line):
        """These are the bases, and then t and t' in each round."""
        self.logs[line["out"]["b"], line["out"].get("o", 0)] = line["n"]
        self.due[line["out"]["b"]] = self.due.get(line["out"]["b"], bool(self.bases)) + 1  # t starts as 0
        if not self.bases:
            self.bases = mark = Mark("bases", len(self.runs), self.rounds[-1].time)
            self.rounds[-1].error += 1 / ORDER
        else:
            tree, bounds = next(reversed(self.fold_trees.values())), self.header["config"]["chain"]
            need(self.rounds[-1].time > tree.time and not tree.mark, "a round lacks its own tree")
            need(line["out"].get("o", 0) == 4 * len(self.pushes) and line["n"] < 3, "a round lacks its own coins")
            m, i = divmod(len(self.pushes), len(bounds))
            first, tree.coins = (self.pushes[i] if m else tree).line, line["n"]
            need(
                tree.line["in"] == first["in"] | ({"o": m * first["count"]} if m else {})
                and tree.line["count"] == first["count"]
                and "o" not in first["in"],
                "a round commits another's table",
            )
            need(not m or tree.coins == self.pushes[i].coins, "a round lacks the coin of its classes")
            self.rounds[-1].error += bounds[len(self.pushes) % len(bounds)] / ORDER
            tree.mark = mark = Mark("t", tree.line["in"]["b"], 0)
            self.pushes.append(tree)
            if line["out"]["b"] not in self.by_place:
                need(not any(self.marks[line["out"]["b"]].values()), "the rounds' coins don't start afresh")
                self.by_place[line["out"]["b"]] = {}
        self.write({mark}, line["out"], n=2 * line["n"])

    # Trees of products

    def on_trees(self, line):
        marks = self.everything(line["in"], line["out"][0])
        for spot in line["out"]:
            self.write(marks, spot, n=inf)
        source = line["in"]["b"], line["in"].get("o", 0), line["pages"]
        if line["width"] % self.nets[-1].shifts.q == 0:
            self.nets[-1].rows = line["lines"]
        if line.get("top"):
            self.covered[line["out"][0]["b"]] += line["pages"] * line["width"]
            return self.tops.append(source)
        if source[0].startswith(("starts.", "Y.")):
            self.multiplied[source[0]].append((source[1], source[1] + line["pages"] * line["size"]))
        self.nets[-1].reads[self.nets[-1].bucket] -= line["width"] % self.nets[-1].shifts.q == 0
        need(self.covered.pop(source[0], None) in (None, self.buffers[source[0]]["n"]), "a part of a lot is skipped")
        rows, levels = line["rows"], []
        for spot in line["out"][:-1]:
            levels.append((spot["b"], line["pages"] * rows // 2 * line["width"]))
            rows = rows // 2 + (rows // 2 % 2 if rows > 2 else 0)
        self.descents += [(None, source), *levels]
        if line["lines"] == self.nets[-1].shifts.q:  # the items' tree
            net = self.nets[-1]
            net.trials = net.shifts.count // net.rows
            net.items = line["width"] // net.trials
            need(self.buffers[net.picks]["n"] == net.shifts.q * line["width"], "an item lacks its own bits")

    def on_sumcheck(self, line):
        operands, dims = line["summands"][0]["in"], [d["n"] for d in line["summands"][0]["dims"]]
        need("last" not in line or not self.in_G(line.get("masks", line["phi"])), "a sum-check in G has a last degree")
        if line["tag"].endswith("/late/folds"):
            self.g = dims[0]
        elif line["tag"].endswith("/late/keys"):  # over seat, layer and key
            before = sum(len(dict(state["bands"])) for state in self.runs)
            self.bands = [(before + first // (dims[-1] // self.g), a) for first, a in self.bands]
            self.layers = np.arange(before, 1 + max(self.bands)[0])
            self.on_layer = {"b": line["r"]["b"], "o": line["r"].get("o", 0) + (dims[-1] - 1).bit_length()}, len(
                self.layers
            )
        for i in range(len(bounds := self.header["config"]["chain"])) if self.pushes else ():
            if operands[-1]["b"] == self.pushes[i].line["in"]["b"]:
                need(i == self.lifted and len(self.pushes) == self.g * len(bounds), "tables are read out of turn")
                self.check_factors(line, i)
        if operands[0]["b"] in self.on_bits:
            shapes = {
                s["in"][0]["b"]: ([(d["n"], d["at"]) for d in s["dims"]], s["in"][0]["s"], "o" in s["in"][0])
                for s in line["summands"]
            }
            need(
                shapes == {name: ([(n, 7), (128, 0)], [128, 1], False) for name, n in self.on_bits.items()},
                "some bits of the sums are left out",
            )
            self.on_bit, self.on_bits = line["r"], {}
        if self.in_G(line.get("masks", line["phi"])) and self.descents:
            (name, gates), public = self.descents.pop(), [x for x in operands if not x["secret"]]
            need(
                prod(dims) == gates and [x["b"] for x in operands if x["secret"]] == [name] * 2,
                "a tree's level is skipped",
            )
            if all(x["b"] in self.coins or self.buffers[x["b"]]["n"] == 1 for x in public):  # the roots
                [table] = [t for t, net in self.sums.items() if net is self.nets[-1]]
                coins = [x for x in public if x["b"] in self.coins]
                need(
                    self.apart(coins, dims, True)
                    and all(self.spent.setdefault(("roots", x["b"]), self.time) == self.time for x in coins),
                    "a tree's roots lack coins of their own",
                )
                need(
                    all(x in coins or self.consts.get(x["b"]) == [1] for x in public),
                    "a tree's roots have another factor",
                )
                need(
                    all(self.coins[x["b"]][1].time > self.hashed[table] for x in public if x["b"] in self.coins),
                    "a power rule comes too early",
                )
                self.rows_ruled[table].append(
                    prod(dims) * self.nets[-1].shifts.q // self.buffers[self.nets[-1].picks]["n"]
                )
                self.nets[-1].roots = getattr(self.nets[-1], "roots", []) + [
                    set().union(*(self.read(x, dims) for x in public))
                ]
            if self.descents[-1][0] is None:
                self.descended(self.descents.pop()[1])
        super().on_sumcheck(line)
        secrets = [x["b"] for s in line["summands"] for x in s["in"] if x["secret"]] * (
            not line["tag"].endswith("lanes")
        )  # There lambda takes their place.
        self.untaken[line["coef"]["b"]] = {
            i for i, name in enumerate(secrets, line["coef"].get("o", 0)) if not name.startswith("nothing.")
        }

    def descended(self, source):
        """A first tree was made twice, once for its top alone."""
        if source in self.tops:
            self.tops.remove(source)

    def masked_rounds(self, line, k, degree, more, error=1):
        first = len(self.rounds)
        super().masked_rounds(line, k, degree, more, error)
        for its_round in self.rounds[first:] if self.in_G(line.get("masks", line["phi"])) else ():
            its_round.error *= PRIME / ORDER
        need(not (self.in_G(line.get("masks", line["phi"])) and self.gathers), "a sum-check in G follows the switch")

    def on_lanes(self, line):
        for t in (t for t in line["tables"] if t["planes"]["b"].startswith("bucket sums.")):
            self.lanes[t["planes"]["b"]] = [self.consts.get(claim["wl"]["b"]) for claim in t["claims"][:-1]]
        super().on_lanes(line)

    # Folded trees

    def on_foldcommit(self, line):
        need(line["tail"]["b"] in self.random, "a folded tree's tail isn't random")
        self.secrets.take(line["tail"], [768 // self.cards], self.cards)
        need(line["n"] in [2**b for b in range(8, 30)], "a folded tree has a wrong length")
        k = 384 + 2 * self.cards * line["count"]
        self.on_work({"bits": 0}, 2.0 ** (2 * 268 - 1) * (k / 2**127) ** 7)
        need(all(tree.line["in"] != line["in"] for tree in self.pushes[-4:]), "two rounds share a table")
        self.fold_trees[line["tree"]] = SimpleNamespace(
            line=line, k=k, time=self.time, mark=None, opened=None, covered=[]
        )

    def on_foldopen(self, line):
        its_round = self.rounds[-1]
        need(16 * (line["t"] + 2) <= 352, "a folded tree shows too much")
        need(
            line["cell"].bit_count() == 1 and 0 < line["t"] * line["cell"] <= line["n"],
            "a folded tree's cells don't fit",
        )
        for given in line["trees"]:
            tree = self.fold_trees[given["tree"]]
            tree.beside = line
            need(
                not tree.opened and all(tree.line[key] == x for key, x in (given | {"n": line["n"]}).items()),
                "a folded tree is read in two ways",
            )
            tree.opened = its_round
            its_round.positions = max(its_round.positions, agreement(line["n"], tree.k) ** line["t"] + 2**-190)

    def on_foldweigh(self, line):
        need(
            all(self.fold_trees[tree].opened not in (None, self.rounds[-1]) for tree in line["trees"]),
            "a folded tree is weighed by the toss of its positions",
        )
        need(
            len({id(self.fold_trees[tree].beside) for tree in line["trees"]}) == 1,
            "these folded trees were opened apart",
        )
        self.rounds[-1].error += 2**-126
        self.weighed.update(line["trees"])
        self.binary_phi[line["phi"]["b"]] = self.time

    # The switch

    def on_gather(self, line):
        self.gathers[line["out"]["b"]] = [
            (term["in"], term["from"], [term.get(key) for key in SWITCHED]) for term in line["terms"]
        ]

    def on_bitfold(self, line):
        roots = []
        for fold in line["roots"]:
            root = self.root_of(fold)
            starts = [(self.under[name][1], name) for name in root.line["pieces"]]
            root.on_columns = [term for term in fold["terms"] if "eta" in term or "folds" in term]
            for term in root.on_columns:
                if "start" in term:
                    (piece, *cut), start = (
                        root.cuts[tuple(x * (1 if "bits" in term else 64) for x in term["at"])],
                        term["start"],
                    )
                    need(
                        cut == [S := term["shape"][1] * term["R"] // 2, term["shape"][0], 0, S, 6],
                        "a piece is cut in two ways",
                    )
                else:
                    at, piece = max(x for x in starts if x[0] <= term["at"])
                    start = term["at"] - at
                fixed = self.hashed.get(piece) or self.committed[piece]
                need({*term.get("folds", ())} <= self.weighed, "a folded tree has no weights")
                for tree in map(self.fold_trees.get, term.get("folds", ())):
                    need(tree.opened.time > fixed and start == 0, "positions come before the second root")
                    tree.covered.append((term["from"], term["from"] + 2 * self.cards * term["count"]))
                    tree.piece = piece
                need(len(term.get("folds", ())) in (0, min(32, self.g)), "a piece has pairs without a tree")
                if "eta" in term:
                    need(
                        not piece.startswith("piece.")
                        or term["right"]["b"] in self.on_runs
                        and term["count"] == self.buffers[term["right"]["b"]]["n"],
                        "a table's pairs have other weights",
                    )
                    self.switched_rows[piece].append(
                        (start // term.get("len", 1), (start + term["count"]) // term.get("len", 1))
                    )
                    self.switched[term["eta"]["b"]].append((piece, start, [term.get(key) for key in SWITCHED]))
                    self.weigh(
                        self.everything(*(term[key] for key in ("left", "right", "pages", "dense") if key in term)),
                        ("pairs", piece),
                    )
            roots.append(
                fold | {"terms": [term for term in fold["terms"] if "eta" not in term and "folds" not in term]}
            )
        super().on_bitfold(line | {"roots": roots})

    def on_bitweigh(self, line):
        own = {x["tree"]: [term for term in x["terms"] if "start" in term] for x in line["roots"]}
        for name, root in self.roots.items():
            need(
                own.get(name, []) == [{key: x for key, x in term.items() if key != "sums"} for term in root.on_columns],
                "the end weighs other columns than the folds",
            )
        others = [x | {"terms": [term for term in x["terms"] if "start" not in term]} for x in line["roots"]]
        super().on_bitweigh(line | {"roots": [x for x in others if x["terms"]]})

    def on_unpack(self, line):
        name = line["in"]["b"]
        if name in self.gathers:
            need(line["out"]["b"] not in self.committed, "M is spelled too late")
            self.gathers[name] = SimpleNamespace(
                terms=self.gathers[name], sheet=line["out"]["b"], first=line["out"].get("o", 0)
            )
        elif name in self.switched:
            self.write({Mark("eta", name, 0)}, line["out"], n=128 * line["n"])
        else:
            super().on_unpack(line)

    def on_lift(self, line):
        if (name := line["in"]["b"]) not in self.switched:
            return super().on_lift(line)
        self.write({Mark("eta", name, 0)} | self.read(line["w"], n=128), line["out"], n=line["n"])

    def check_switch(self):
        need(not self.descents and not self.tops, "a tree is left without its sum-checks")
        [sheet] = {M.sheet for M in self.gathers.values()}
        target, root, bits = ("sheet", sheet), self.committed[sheet], set(self.bits_in(sheet))
        for M in self.gathers.values():
            etas = [
                eta for eta, terms in self.switched.items() if sorted(map(repr, M.terms)) == sorted(map(repr, terms))
            ]
            need(len(etas) == 1, "M and the binary equation have different weights")
            eta, terms = etas[0], self.switched.pop(etas[0])
            self.pool = self.pool or any(piece in self.holder.values() for piece, *_ in terms)
            need(
                self.coins[eta][1].time > root and target in self.reach[Mark("eta", eta, 0)],
                "eta comes before M, or doesn't weigh it",
            )
            need((area := (M.first, M.first + 128 // self.cards * 128)) in bits, "M isn't tested as bits")
            need(
                {piece for piece, *_ in terms if piece.startswith("piece.")} <= {tree.piece for tree in self.pushes},
                "a piece has pairs without a tree",
            )
            M.lines = [x for x in self.terms[sheet, 1] if self.area(x)[0] < area[1] and area[0] < self.area(x)[1]]
            need(
                [(self.area(x), x["dims"], x["out"]["s"]) for x in M.lines]
                == [(area, [128 // self.cards, 128], [128, 1])] * 3,
                "some bits of M are left out",
            )
        first = max(M.first for M in self.gathers.values()) + 128 // self.cards * 128
        digits = [line for line in self.terms[sheet, 1] if self.area(line)[0] == first]
        need(
            (first, first + 128 // self.cards * 32) in bits
            and len(digits) == 3
            and len(self.counts_of) == len(self.gathers),
            "the counts aren't spelled in bits",
        )
        numbers, lowest, _ = digits
        for line in numbers, lowest:
            self.tell_apart(line["in"][:1], [128 // self.cards], sheet)
            need(self.coins[line["in"][0]["b"]][1].time > max(self.binary_phi.values()), "G's end has old coins")
        on_M = {
            self.on_M.get(x["b"])
            for M in self.gathers.values()
            for x in M.lines[0]["in"]
            if x == {"b": x["b"], "s": [128, 1]}
        }
        need(
            on_M == {(x, numbers["in"][0]["b"]) for x in self.readings_of_pairs}
            and sorted(self.readings_of_pairs.values()) == [False, True]
            and len(self.gathers) == 2
            and numbers["in"][1]["b"] in self.doublings
            and (numbers["dims"][1], numbers["in"][1]["s"]) == (32, [0, 1]),
            "the digits don't count M's bits",
        )
        need(
            any(m.name == lowest["in"][0]["b"] for m in self.with_phi[self.G_phi]),
            "the lowest digits aren't the bits of G's phi",
        )

    def tested(self, marks):
        super().tested(marks)
        for m in marks:
            if m.kind == "G phi":
                self.with_phi[m.name] |= marks

    # Carried folds

    def check_returns(self, numbers, sizes):
        """A fold's two numbers follow the others. They return together, under a coin that weighs u."""
        *carried, of_k, _ = [[prime for prime in self.primes.values() if marks & prime.closing] for marks in numbers]
        count = self.folds.pop(next(name for name, prime in self.primes.items() if prime is of_k[0]), 0)
        first = len(carried) - count
        for i in range(first, first + count, 2):
            need(
                carried[i] == carried[i + 1] and len(carried[i]) == 2 and carried[i][0] is of_k[0],
                "a fold's number doesn't return exactly once",
            )
            coins = [
                m
                for m in numbers[i] & numbers[i + 1]
                if m.kind == "rule" and m.time == carried[i][1].time and sum(m in other for other in numbers) == 2
            ]
            need(any(("cells", "u") in self.reach[m] for m in coins), "a fold's number returns without its claim")
            need(
                all(self.spent.setdefault(("return", m), numbers[i]) is numbers[i] for m in coins),
                "two folds return under one coin",
            )
        super().check_returns(*(x[:first] + x[first + count :] for x in (numbers, sizes)))

    # The whole program

    def fixed(self, target):
        return 0 if target[1].startswith("bucket sums.") else super().fixed(target)

    def conclude(self):
        super().conclude()
        need(not self.folds, "a fold has no number")
        need(not (lost := [name for name, left in self.untaken.items() if left]), f"the terms of {lost} are lost")
        need(
            not (again := [name for name, n in self.due.items() if self.writers[name] != n]),
            f"{again} are written again",
        )
        for name, parts in self.multiplied.items():
            need(
                [0, *(b for _, b in parts)] == [*(a for a, _ in parts), self.buffers[name]["n"]],
                "some pages meet no power rule",
            )
        self.end_run()
        for state in self.runs:
            vars(self).update(state)
            self.check_run()
        need(
            not self.switched and len(self.fold_trees) == sum(len(state["pushes"]) for state in self.runs),
            "a switch or a tree belongs to no run",
        )

    def check_run(self):
        need(self.lifted == len(self.header["config"]["chain"]), "a push lacks its factors")
        self.check_switch()
        (S, start), (S2, end) = self.sums.items()
        U, last = ("sheet", self.U), self.pushes[-1].time
        for net in start, end:
            need(
                net.wired == {(net.trials, net.items)} and net.reads == {net.picks: 1 + len(net.roots), net.bucket: 1},
                "a rule doesn't read its net",
            )
            net.shifts.round.error += (1 / net.shifts.q + 2.0**-net.items) ** net.trials
        for table in S, S2:
            B, weights = max(self.widths_of[table], default=0), [0] * 128
            for quarters, lanes in zip(self.quarters[table], self.lanes[table], strict=True):
                weights = [w + quarters[b // 32] * lanes[b % 32] for b, w in enumerate(weights)]
            need(
                B < 125
                and self.widths_of[table] == [B] * len(self.cells)
                and weights == [2**b * (b < B) for b in range(128)],
                "the two rules on a table of sums read other bits",
            )
            need(
                sorted(self.sum_rows[table]) == sorted(self.switched_rows[table])
                and self.rows_ruled[table] == [b - a for a, b in self.sum_rows[table]],
                "some sums meet no power rule",
            )
            need(
                all(
                    ("table", table) in self.reach[Mark("quarters", (table, i + 1), 0)]
                    for i in range(len(self.quarters[table]))
                ),
                "a claim on a table of sums is lost",
            )
        need(not any(self.runs_left.values()) and not self.on_bits, "a term on a table or on bits is lost")

        closing = [
            prime.closing
            for prime in self.primes.values()
            if any(U in self.reach[m] and ("table", S) in self.reach[m] for m in prime.closing)
        ]
        need(
            len(closing) == 1 and start.time > self.committed[self.U],
            "U isn't the closing's fold, or its net comes too early",
        )
        need(
            U in self.reach[Mark("net", self.nets.index(start), 0)]
            and self.rules_on(("table", S), U, after=self.hashed[S]),
            "the sums of u aren't tested",
        )
        need(
            self.bases.time > self.hashed[S]
            and len(start.roots) == len(end.roots) == len(self.cells) == len(set(self.Y.values())),
            "a lot lacks a power rule",
        )
        need(max(m.time for marks in start.roots for m in marks) < self.pushes[0].time, "beta comes too late")
        for e, early, late in zip(dict.fromkeys(self.Y.values()), start.roots, end.roots):
            Y = {("pairs", name) for name, source in self.Y.items() if source == e}
            need(
                sum(self.buffers[name]["n"] for _, name in Y if name in self.multiplied) * 2 == self.buffers[e]["n"],
                "a part of a lot has no Y",
            )
            need(
                all(last < self.committed[name] < end.time for _, name in Y),
                "Y comes before the last round, or after its net",
            )
            need(
                all(
                    Y | {("pairs", table)} <= self.reach[m] for table, marks in ((S, early), (S2, late)) for m in marks
                ),
                "a power rule's terms are lost",
            )
        held = {x for x in self.reach[Mark("net", self.nets.index(end), 0)] if x[0] == "table"}
        need(held and self.rules_on(("table", S2), *held, after=self.hashed[S2]), "the sums of e aren't tested")
        need(
            all(
                self.fixed(x) < min(prime.time for prime in self.primes.values() if prime.closing is closing[0])
                for x in held
            ),
            "e reads a table that isn't held",
        )
        for tree in self.pushes:
            need(
                tree.mark and sorted(tree.covered) == [(0, 352), (352, 384), (384, tree.k)],
                "a folded tree isn't held to its second root",
            )
            need(
                ("pairs", tree.piece) in self.reach[tree.mark] and held & self.reach[tree.mark],
                "a round's coins aren't used",
            )
        need(
            all(
                ("pairs", tree.piece) in self.reach[self.bases]
                for tree in self.pushes[:: len(self.header["config"]["chain"])]
            ),
            "the steps aren't taken back",
        )
        need(self.pool, "the pool isn't switched")
        need({S, S2} <= self.fitting, "a table of sums may have check sums that don't fit")
        self.check_held(held, self.hashed[S2], {("table", S), ("table", S2)})

    def check_held(self, held, end, own):
        """What fixes a layer's sums is hashed before their prime, pass by pass, but for tables of keys. Rules on it wait for the run's end."""
        tables = lambda *mark: {x for x in self.reach[Mark(*mark, 0)] if x[0] == "table"} - own
        claimed, keys = set().union(*(tables("returned", a) for _, a in self.bands)), set()
        for c, time in self.ruling.items():
            need(
                (values := tables("ruling", c)) and max(map(self.fixed, values)) < self.earliest[self.born[c]],
                "values are weighed before they are fixed",
            )
            ruled = {x for x in claimed if any(m.time == time for m in self.rules_on(x, *values))}
            need(
                len(ruled) < 2 and {name for _, name in ruled} <= self.fitting,
                "a table of keys has no rule of its own, or check sums that may not fit",
            )
            keys |= ruled
        by_layer = {
            layer: (tables("layer", layer) if len(dict(self.bands)) > 1 else held | claimed) - keys
            for layer, _ in self.bands
        }
        mates = lambda x: (
            {("table", name) for name in self.under[x[1]][0].line["pieces"] if name in self.tick_of}
            if x[1] in self.under
            else {x}
        )
        placed = Counter()
        for x in (held | claimed) - set().union(keys, *by_layer.values()):  # A prescribed table lies with its sources.
            sources = self.sources(x)
            owners = [
                layer
                for layer, given in by_layer.items()
                if {y for y in sources if self.is_hashed(y)} <= set().union(*map(mates, given)) - keys - own
            ]
            need(len(owners) == 1 and not self.is_hashed(x), f"{x[1]} belongs to no layer")
            placed[owners[0]] += 1
            by_layer[owners[0]] |= sources
        need(len({placed[layer] for layer in by_layer}) == 1, "the layers differ in their prescribed tables")
        held = held.union(*({*self.sources(x)} for given in by_layer.values() for x in given))
        for layer, own_tables in by_layer.items():
            times, fixed = [self.earliest[self.born[a]] for i, a in self.bands if i == layer], sorted(
                map(self.fixed, own_tables)
            )
            need(fixed and len(fixed) % len(times) == 0, f"layer {layer} has no held tables")
            need(
                all(x < times[i * len(times) // len(fixed)] for i, x in enumerate(fixed)),
                f"layer {layer} is weighed before it is held",
            )
        held = {name for _, name in held | claimed}
        held |= {name for x in held for _, name in mates(("table", x))}  # Some serve only the bounds.
        need(all(self.tick_of[name].root > end for name in held), "a held table ticks before its run's end")
        bounding = [
            m
            for name in held
            for m in self.rules_on(("table", name))
            if {x for kind, x in self.reach[m] if kind != "sheet"} <= held
        ]
        need(all(m.time > end for m in bounding), "a bounding rule joins before its run's end")

    def is_hashed(self, table):
        return table[1] in self.hashed or any(
            kind == "words" for m in self.rules_on(table) for kind, _ in self.reach[m]
        )

    @kept
    def sources(self, table):
        """The table and all that fixes it. The rules of a prescribed one show at its copy, and may read no coin of the run."""
        if self.is_hashed(table):
            return frozenset([table])
        copy = "table", self.tick_of[table[1]].copies[table[1]][0]
        rules = [m for m in self.rules_on(copy) if m.time < self.tick_of[copy[1]].read[copy[1]]]
        need(
            not {m.time for m in self.weighing[copy]} & {prime.time for prime in self.primes.values()},
            f"{table[1]} has exact rules",
        )
        need(
            not any(
                copy in targets
                for m, targets in self.reach.items()
                if m.kind in ("returned", "ruling", "t", "bases", "net", "layer")
            ),
            f"the rules of {table[1]} read coins",
        )
        read = {x for m in rules for x in self.reach[m] if x[0] == "table"} - {copy, table}
        need(read, f"nothing fixes {table[1]}")
        return frozenset([table]).union(*map(self.sources, read))

    def target(self, x):
        return ("region", x.name) if hasattr(x, "carried") and hasattr(x, "held") else super().target(x)

    def find_rules(self, F):
        """What weighs a fold's numbers weighs its layer's sums."""
        for r in F.regions:
            a, on_m, *c = ({"b": x.buffer.name} for x in (r.carried.a, r.carried.on_m, r.carried.c0, r.carried.c))
            need(
                all(
                    m.time > self.fixed(self.target(t))
                    for m in self.everything(a, on_m, *c)
                    if m.kind in COINS
                    for t in (*r.held, *r.others)
                ),
                f"{r} is weighed before it is held",
            )
            need(
                all(("cells", "u") in self.reach[Mark("returned", x["b"], 0)] for x in (a, on_m)),
                f"the fold of {r} returns under other weights",
            )
            need(
                any(kind == "table" for kind, _ in self.reach[Mark("returned", c[1]["b"], 0)]),
                f"the keys of {r} have no claim",
            )
            need(
                {*map(self.target, r.keys.reads if r.keys else ())} <= self.reach[Mark("returned", a["b"], 0)],
                f"the table of the keys of {r} has no claim",
            )
            need(
                {self.target(t)[1] for t in (r.keys.reads - {*r.held} if r.keys else ())} <= self.fitting,
                f"the table of the keys of {r} may have check sums that don't fit",
            )
            for mark in self.everything(*c):
                self.reach[mark].update(map(self.target, [r, *r.held, *r.others]))
        held = {t for r in F.regions for t in r.held}
        need(
            all(
                self.tick_of[self.target(t)[1]].root > self.hashed[self.target(r.last)[1]]
                for r in F.regions
                for t in r.held
            ),
            "a held table ticks before its run's end",
        )
        across = [
            a.reads
            for a, _ in F.joined
            if any(v.is_card and v != F.card for term in a.terms for x, own in term.factors if x.reads for v in own)
        ]
        need(
            all(any(t in reads <= held for reads in across) for r in F.regions for t in r.copied),
            "no bounding rule makes the cards' copies equal",
        )
        need(
            all(F.latest.get(a) in (None, *held) for a, _ in F.joined if a.reads <= held),
            "a bounding rule may join too early",
        )
        return super().find_rules(F)
