# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Commitments, their folds, tests and openings (spec/PROTOCOL.md, section 4)."""

from itertools import accumulate
from math import inf, log2, prod, sqrt
from types import SimpleNamespace

import numpy as np

from plan import onefold
from plan.audit.common import ADVICE, COINS, PRIME, SLACK, TOLD, Mark, factors, named, need, pad, plain, written


class Commitments:
    def on_commit(self, line):
        need(self.once or line.get("stack") in (None, *self.stacks), "a stack isn't fixed at the start")
        need(
            line["tree"] not in self.trees and line.get("points", 2) >= 2,
            "a commitment has another's name, or too few outside points",
        )
        self.on_work({"bits": 0})
        tree = self.trees[line["tree"]] = SimpleNamespace(
            line=line,
            keep=line.get("keep"),
            round=self.rounds[-1],
            shown=0,
            powers={},
            terms={},
            rho=None,
            row_coins=(),
            own_mix=set(),
            used=set(),
            mix=None,
            joined=False,
            tested=False,
            mixes=set(),
            answers=Mark("answers", line["tree"], self.time),
            running=line.get("stack") in ("weights", "master/weights", "master/safeguard", "index"),
        )
        if not tree.keep:
            need(
                (line["tails"] - line.get("skip", 0)) * (self.cards if line.get("woven") else 1)
                >= line.get("points", 2),
                "the pad is too short",
            )
            self.spent["own", line["z"]["b"]] = tree
        self.write({tree.answers}, line["answers"], n=inf)
        self.outside[line["z"]["b"]] = line.get("points", 2)
        self.grouped += [line["len"]] if tree.running else []
        whole = [x["b"] for x in line.get("parts", ()) if x["len"]]
        need(
            len({*whole}) == len(whole)
            and self.sheets.isdisjoint(whole)
            and all(
                x == {"b": x["b"], "rows": x["rows"], "len": x["len"], "stride": x["len"]}
                and (x["rows"] * x["len"] == self.buffers[x["b"]]["n"] if x["len"] else x["b"] in whole)
                for x in line.get("parts", ())
            ),
            "a sheet is committed in part, or twice",
        )
        self.sheets.update(whole)
        for part in line.get("parts", [{"b": tree.keep}]):
            if part["b"].startswith("words."):
                self.hashed[self.packs[part["b"]]] = self.time
            else:  # A sheet may hold folds of words.
                self.packs.pop(part["b"], None)
            self.committed[part["b"].split(".")[0] if part["b"].startswith(ADVICE) else part["b"]] = self.time
            self.marks.pop(part["b"], None)

    on_given = on_commit

    def on_once(self, line):
        self.once = True

    def on_bind(self, line):
        need(not self.rounds, "the words are bound after a coin")
        self.bound = True

    def on_words(self, line):
        need(getattr(self, "bound", "tape" in self.header), "the words aren't bound")
        if line["out"]["b"].startswith("words.") and not line["first"]:
            self.told = line["n"]
            self.write({TOLD}, line["out"], n=inf)

    def on_tie(self, line):
        need(line["z"]["b"] in self.coins, "a copy's points aren't plain coins")
        need(
            {*self.spent["evaluated"], *self.spent["tied pads"]} <= {self.skip(line)}
            and line.get("skip", 0) == self.skip(line)
            and "pad" not in line,
            "a copy's answers don't read its pads",
        )
        self.tie_line = line
        self.tie, self.tie_points = Mark("tie", line["stack"], self.time), self.read(line["z"], n=line.get("points", 2))
        self.write({self.tie}, line["in"], n=inf)

    running_length = 0

    def on_foldrows(self, line):
        if line["add"]:
            self.running_length = max(self.running_length, line["n"])

    def on_early(self, line):
        [tree] = (tree for tree in self.trees.values() if tree.keep == line["keep"])
        tree.running, stack = True, tree.line["stack"]
        need(stack != "index" or {x["b"] for x in line["parts"]} <= self.keyless, "the index shows a secret")
        self.folded[stack], self.running_length = max(self.folded[stack], self.running_length), 0

    def on_open(self, line):
        tree = self.trees[line["tree"]]
        rows = line if tree.keep else tree.line
        tree.shown += line["t"]
        tree.shape = rows["tails"], [(part["rows"], part["len"]) for part in rows["parts"] if part["len"]]
        tree.across = line.get("across")
        self.shown_by |= {
            line["cols"]["b"]: (tree, line["t"]),
            tree.line["answers"]["b"]: (tree, tree.line.get("points", 2)),
        }
        tree.tested |= not tree.shape[1]  # Empty rows mean nothing.
        if public := line.get("stack") == "index":
            need(tree.keep in self.index_tensors, "the index holds something else")
            need({part["b"] for part in rows["parts"]} <= self.keyless, "the index shows a secret")
            firsts = dict(
                zip((x["b"] for x in rows["parts"]), accumulate((x["rows"] for x in rows["parts"]), initial=0))
            )
            lengths = {x["b"]: x["len"] for x in rows["parts"]}
            places = [self.placed.get(x, (x, 0, 0)) for x in self.index_tensors[tree.keep]]
            need(all(b in firsts for b, *_ in places), "a tensor of the index isn't opened")
            self.public[tree.keep] = (
                *map(tree.line.get, ("start", "rows", "total", "n", "len")),
                [(firsts[b], first, lengths[b], pitch) for b, first, pitch in places],
            )
        need(
            public
            or self.random.get(rows["tail"]["b"])
            == ("proof" if not tree.keep else "master" if self.once else "weights"),
            "the tails aren't random",
        )
        need(
            public or (rows["tail"]["b"] in self.second) == line.get("stack", "").endswith("safeguard"),
            "the tails have another stack's key",
        )
        if line.get("stack", "").endswith("safeguard") and not self.compares_rows:
            self.second_rows.add((*map(tree.line.get, ("start", "rows", "total", "n", "len", "tails")),))
        need(
            self.spent.setdefault(("kept", line.get("keep", line["tree"])), tree) is tree,
            "two commitments have one name",
        )
        joined = self.cards if line.get("woven") else 1  # so many cards' rows form one
        need(
            all(line.get(key) == tree.line.get(key) for key in ("woven", "salt", "keep", "stack", "start", "n"))
            and line["rows"] == tree.line.get("rows", sum(x["rows"] for x in tree.line.get("parts", ()))),
            "commit and open differ",
        )
        need(
            all(line[key] == tree.line[key] for key in {"tail", "tails"} & line.keys() & tree.line.keys()),
            "commit and open have different tails",
        )
        need(
            line["rows"] == (tree.line["rows"] if tree.keep else sum(part["rows"] for part in rows["parts"])),
            "commit and open have different rows",
        )
        need(
            public
            or "salt" in line
            or not (tree.keep or self.once)
            and line["rows"] * self.cards >= 3 * joined
            and line["n"] <= 2**31,  # Outside points may meet a larger domain.
            "a leaf can be guessed",
        )
        need(
            public
            or (
                rows["tails"] >= tree.shown + pad(rows["tails"])
                if tree.keep
                else joined * rows.get("skip", 0) >= tree.shown + 2
            ),
            "the tails are too short",
        )
        need(public or not tree.keep or "pad" not in line, "the prover counts with another pad")
        its_round = self.rounds[-1]
        tree.worked, tree.columns = its_round.time, Mark("columns", line["tree"], self.time)
        self.write({tree.columns}, line["cols"], n=inf)
        self.write({tree.columns._replace(kind="positions")}, {"b": line["pos"]}, n=inf)

        # The positions, the outside points and the fold (SECURITY.md, section 3). The last two get no credit for work.
        length = rows["tails"] + max(tree.line.get("len", 0), *(part["len"] for part in rows["parts"]))
        if tree.running:  # Their fold may be longer.
            stack = tree.line["stack"]
            length = rows["tails"] + max(
                self.running_length,
                self.folded[stack],
                *(x.line["len"] for x in self.trees.values() if x.line.get("stack") == stack),
            )
        length, n = joined * length, line.get("used", line["n"])
        need(n == tree.line.get("used", tree.line["n"]) and length < n <= line["n"], "the code's length is wrong")
        rate = length / n
        alpha = (1 + 1 / SLACK) * sqrt(rate)
        need(alpha < (1 + rate) / 2, "the radius is that of unique decoding")
        members, points = (alpha - rate) / (alpha**2 - rate), (SLACK + 1) ** 5 * n / rate**1.5
        tree.length, tree.code, tree.draw = length, (n, length, line["t"]), its_round
        if not self.one_fold or "points" not in tree.line:  # The last commitments keep two uniform rows.
            need(
                not self.one_fold or tree.keep or [part["rows"] for part in rows["parts"][:2]] == [1, 2],
                "one fold needs more outside points",
            )
            self.two_folds += [(tree, line["rows"])] * bool(self.one_fold and tree.keep)
            its_round.positions = max(its_round.positions, alpha ** line["t"])
            tree.code = None
        tree.round.error += (
            2 * (members * length) ** 2 + self.cards * line["rows"] * (n if tree.code else points) + members
        ) / PRIME**2

    def guard(self, line):
        """Notes the terms that conclude() looks for."""
        if "who" not in line:
            return
        op, out, shown = line["op"], str(named(line.get("out", 0))[0]), None
        views = factors(line)
        plain(line, views, *((set(), ()) if self.member else (self.zeros, self.toss_of)))
        self.check_fresh(line, views)
        self.written_once(line)
        self.follow_grams(line, views)
        if line["who"] != "p" and (op == "eq" or op == "sum" and views):
            self.follow_cards(line, views)
        if (
            op == "send"
            and (name := line["in"]["b"]).startswith("t.")
            and self.buffers[name].get("each")
            and line["tag"] != "finish/tape"
        ):
            self.spent["sent", name] = self.time  # values of clients
            self.unjoined.add(name)
        need(
            op != "eq"
            or line["n"] == 1
            or line["r"]["b"].startswith("r.")
            or self.read(line["r"])
            or ("sent", line["r"]["b"]) in self.spent,
            "a point is constant",
        )
        need(
            op != "products"
            or "sets" not in line["tag"]
            or self.read(line["x"])
            or line["x"]["b"].startswith("const.")
            and self.buffers[line["in"]["b"]]["kind"] == "field",
            "a set's point is constant",
        )
        if op == "sum" and line["who"] != "p" and len(views) > 1:
            runs = sorted(
                {
                    (x["b"], *self.span(x, line["dims"]), str(x))
                    for x in views
                    if x["b"] in self.toss_of and "l" not in x
                }
            )
            need(all(a[0] != b[0] or a[2] <= b[1] for a, b in zip(runs, runs[1:])), "two factors share coins")
            if (
                views[1]["b"].startswith("phi.") and line["dims"] == [2] and self.apart(views[:1], [2], False)
            ):  # e' and e''
                self.write({Mark("last", views[1]["b"], self.toss_of[views[0]["b"]].time)}, line["out"], n=2)
            if out.startswith(("phi.", "weights.")) and (sent := self.spent.get(("sent", name := views[0]["b"]))):
                found = self.apart(
                    views[1:], line["dims"] * out.startswith("phi."), self.buffers[name].get("each")
                )  # A choice picks one of them.
                need(
                    found and found[1] and min(self.toss_of[x].time for x, *_ in found[0]) > sent,
                    "values that are told lack later coins of their own",
                )
                self.unjoined.discard(name)
            if out.startswith("weights."):
                if views[1]["b"] in self.copied and len(views) == 2 and line["scale"] == -1:  # w, on a stack's values
                    w = views[0] | {"s": [max(views[0]["s"])]}
                    need(
                        self.apart([w], [2], False)
                        or any(x["in"][0]["b"].startswith("coef.") for x in self.makers[w["b"]] if x["op"] == "sum"),
                        "a fold's term has fixed weights",
                    )
                self.spent["valued", views[1]["b"]].append(self.how_many(views[1], line["dims"]))
                if line["scale"] == -1:
                    self.spent["weighed by", out].append((*views[:2], self.span(line["out"], line["dims"])))
                self.spent["valued in", views[1]["b"]] = out, self.span(line["out"], line["dims"])
                if views[-1]["b"].startswith("powers.") and line["tag"].endswith("whole"):
                    need(self.apart([views[0] | {"s": []}], [], True), "the cards share a coin")
        if (
            op == "sum"
            and line["who"] != "p"
            and views
            and (out.startswith("weights.") or (shown := views[0])["b"].startswith("shown."))
            and (end := self.spent.get(("powers", views[-1]["b"])))
        ):
            end.append((*self.span(views[-1], line["dims"]), self.how_many(views[-1], line["dims"])))
            folds = [1 if s else n for n, s in zip(line["dims"], views[-1]["s"])]
            need(
                shown or prod(folds) == 1 or self.apart(views[:-1], folds, False),
                "two folds share the weights on their words",
            )
            steps = sorted((s, n) for s, n in zip((shown or line["out"])["s"], line["dims"]) if n > 1)
            need(all(a * n <= b for (a, n), (b, _) in zip([(1, 1), *steps], steps)), "words of a fold share a place")
        if (
            op == "sum"
            and [x["s"] for x in views] == [[1, 0], [0, 1]]
            and [self.spent.get(("variable", x["b"])) for x in views] == line["dims"]
        ):
            self.spent["y"].append(out)
            self.spent["powers", out] = [(0, 0, 0), (prod(line["dims"]), inf, inf)]
        # on a share of F b
        if (
            op == "sum"
            and self.tape
            and self.tape.free | self.tape.outs.keys()
            and out.startswith("weights.")
            and (line["dims"], len(views)) == ([2], 1)
        ):
            need(
                self.apart(views, [2], False)
                and self.toss_of[views[0]["b"]].time > self.tape.before
                and not self.spent["share", str(views)],
                "shares of the folds share coins, or have old ones",
            )
            self.spent["share", str(views)] = True
            self.spent["shares"] += [(views[0]["b"], views[0].get("o", 0) + i) for i in (0, 1)]
        if op == "sumcheck":
            self.last_phi, first = line["phi"]["b"], line["summands"][0]
            need(
                not line["tag"].endswith("links")
                or self.apart(first["in"][:-1], [d["n"] for d in first["dims"]], True),
                "a link's terms share coins",
            )
            for s in (
                s for s in line["summands"] if s["in"][-1]["b"].startswith("words.") and s["in"][-1].get("pow") == 2
            ):
                found = self.apart(s["in"][:-1], [d["n"] for d in s["dims"]], True)
                self.spent["bits", s["in"][-1]["b"]] = (
                    found and min(self.toss_of[name].time for name, *_ in found[0]) > self.committed[s["in"][-1]["b"]]
                )

    def kept_codes(self):
        frame = lambda stack: self.header.get("model" if stack.endswith("weights") else stack.removeprefix("master/"))
        return {
            (x.line["stack"], frame(x.line["stack"]), x.length, x.shape[0], *map(x.line.get, ("n", "total", "cosets")))
            for x in self.trees.values()
            if x.keep
        }

    def how_many(self, view, dims):
        return prod(n for n, s in zip([self.cards, *dims], [view.get("c"), *view["s"]]) if s)

    def picked(self, view, dims):
        """Those that it reads on any card, or None if a list leaves that open."""
        at, steps = np.array([view.get("o", 0)]), lambda x: [x.get("c", 0), *x["s"]]
        if by := view.get("l"):
            if by["b"] not in self.lists or "l" in by or any(a and b for a, b in zip(steps(view), steps(by))):
                return None
            at = at + view["ls"] * np.unique(np.take(self.lists[by["b"]], self.picked(by, dims)))
        for step, n in zip(steps(view), [self.cards, *dims]):
            at = np.unique(np.add.outer(at, step * np.arange(n))) if step else at
        return at[at < self.buffers[view["b"]]["n"]]

    def places(self, view, dims):
        """The same as an index, which None leaves open."""
        if "l" in view:
            return self.picked(view, dims)
        steps = zip([view.get("c", 0), *view["s"]], np.indices([self.cards, *dims], sparse=True))
        return view.get("o", 0) + sum(s * i for s, i in steps if s)

    def check_fresh(self, line, views):
        """No message comes between coins and their first use. A function's folds may wait; conclude() tests their coins."""
        op, dims = line["op"], line.get("dims", ())
        spots = (
            [(line["r"], (line["n"] - 1).bit_length())]
            if op == "eq"
            else [(line["z"], 2)] if op == "tie" else [(line["w"], 1)] if op == "powers" else []
        )
        spots += [
            (c[key], n) for c in line.get("claims", ()) * (op == "gram") for key, n in (("wa", line["A"]), ("wl", 32))
        ]
        if op == "tapes":
            spots += zip(
                (line["card"], line["high"], line["low"], *line["tables"]),
                (self.cards, 2 * line["gates"] // line["run"], line["run"], *(2**n for n in line["bits"])),
            )
        waits = (
            op in ("sumcheck", "gram")
            or "prime" in line
            or "/folds" in line["tag"]
            or str(named(line.get("out", 0))[0]).startswith("fold.")
        )
        spots = [(x | {"s": [1]}, [n]) for x, n in spots]
        spots += [(x, [d["n"] for d in s["dims"]]) for s in line.get("summands", ()) for x in s["in"]]
        spots += [(x, dims) for x in ([line["in"]] if op == "copy" else views * (op == "sum"))]
        for x, dims in (spot for spot in spots if spot[0]["b"] in self.toss_of):
            used = self.used.setdefault(name := x["b"], np.zeros(self.buffers[name]["n"], bool))
            at = self.picked(x, dims)
            need(
                waits or self.toss_of[name].time >= self.message or used[at].all(),
                "coins are older than a message before their first use",
            )
            used[at] |= at is not None
        if op in ("commit", "bitcommit", "tie", "send"):
            self.message = self.time

    def follow_grams(self, line, views):
        """Step 6 joins, under plain coins, the entry rules, the unused rows and each row's total."""
        out, dims = line.get("out"), line.get("dims")
        if line["op"] == "sums":
            self.grams = {
                x["G"].get("o", 0): (x["planes"]["b"], x["planes"].get("o", 0)) for x in line["tables"]
            }, self.buffers[line["tables"][0]["G"]["b"]]["n"]
            self.grams[0].update({r["blank"]: None for r in line.get("regions", ())})
        elif (
            line["op"] == "sum"
            and views
            and self.ticks
            and out["b"].startswith("weights.")
            and not self.buffers[out["b"]].get("each")
        ):
            (at, n), coins = self.grams, views[0]
            if self.buffers[out["b"]]["n"] == n and line["tag"].endswith("gram"):
                count = max(self.lists[coins["l"]["b"]]) + 1 if "l" in coins else prod(dims)
                own = {(coins["b"], coins.get("o", 0) + i) for i in range(count)}
                need(
                    coins["b"] in self.toss_of
                    and ("l" in coins or self.apart(views, dims, False))
                    and not own & self.on_grams,
                    "rules on G share coins, or have none",
                )
                self.on_grams |= own
                first = out.get("o", 0) if "l" in coins else max((x for x in at if x <= out.get("o", 0)), default=None)
                self.ruled.setdefault(
                    (at.get(first), "l" in coins), count * (self.how_many(out, dims) if "l" in coins else 1)
                )
                R = self.ticks[-1].R.get(table := (at.get(first) or [0])[0], 0)
                if "l" not in coins and (out.get("o", 0), out["s"] * (count > 1), dims) == (
                    first + (R - count) * (R + 1),
                    [R + 1] * (count > 1),
                    [count],
                ):
                    self.spent["last rows", table] = count
                self.unlaid[out["b"], out.get("o", 0)] = None
            elif (
                len(views) == 1
                and line["scale"] == -1
                and out["s"][-1] == dims[-1] + 1
                and prod(dims) * dims[-1] == self.buffers[out["b"]]["n"]
            ):
                need({*self.unlaid.values()} <= {out["b"]}, "rules on G don't reach the rows")
                self.ticks[-1].totals, self.unlaid = (self.apart(views, dims, False) or (0, 0))[1], {}
        elif line["op"] == "copy" and self.unlaid and [dims, line["in"]["s"]] == [dims[:1] * 2, [dims[0], 1]]:
            self.unlaid |= {
                x: out["b"]
                for x in self.unlaid
                if x[0] == line["in"]["b"] and 0 <= x[1] - line["in"].get("o", 0) < prod(dims)
            }

    def check_ends(self):
        need(not self.unjoined, "values that are told aren't joined")
        self.check_pads()
        need(all(vars(tick).get("totals") for tick in self.ticks), "rows' totals aren't held to G")
        [total] = self.bare
        need(
            any(
                total in marks and Mark("last", self.last_phi, m.time) == m and m.time > total.time
                for marks in self.checks["v"]
                for m in marks
            ),
            "the equation isn't checked, or e' comes early",
        )
        need(
            {*self.checks["owed"]} <= set().union(*self.checks["c"])
            and ("verdicts" not in self.batch or self.checks["reveal"]),
            "a client checks nothing",
        )
        for lines in self.checks["clients"]:
            self.check_client(*lines)
        need(
            all(
                any(self.toss_of[m.name if m.kind == "vector" else m.name[0]] is r for r in self.inputs)
                for marks in self.checks["c"]
                for m in marks
                if m.kind in COINS
            ),
            "a client's coins follow another work",
        )
        claimed = set().union(*self.reach.values())
        for tree in (
            tree
            for tree in self.trees.values()
            if tree.mix and tree.shape[1] and ("valued", tree.mix) not in self.spent
        ):
            need(
                ("link" in self.header or ("weights", tree.keep) not in claimed)
                and not any(
                    ("opened", x["b"]) in self.spent or x["b"].startswith((*ADVICE, "words."))
                    for x in tree.line.get("parts", ())
                ),
                "rows' values aren't joined",
            )
        need(
            all(
                max(self.spent.get(("valued", tree.mix), [inf])) >= self.buffers[tree.mix]["n"]
                for tree in self.trees.values()
                if tree.mix
            ),
            "some rows' values aren't joined",
        )
        sheets = {part["b"] for tree in self.trees.values() for part in tree.line.get("parts", ())}
        for masks, weights in ((x, y) for x, y in self.on_masks.items() if self.holder[x] in sheets):
            (out, own, dims), moved = self.spent["held at", masks], self.spent["moved", weights]
            need(
                [(x | {"b": self.sheet_of.get(x["b"])}, y | {"b": masks}, d) for x, y, d in moved] == [(out, own, dims)],
                "masks' weights miss their place",
            )
            need(
                len(self.picked(own, dims)) == self.buffers[masks]["n"] and weights not in self.summed_up,
                "some masks lie in another sheet",
            )
        need(
            {x for key, x in self.spent.items() if key[0] == "shows"} <= {*self.sheet_of.values()},
            "a last commitment's words aren't weighed",
        )
        need(
            all(x & self.all_mixes() for x in self.spent["joined ahead"]),
            "values that were handed over have other weights than their rows'",
        )
        for tree in self.trees.values():
            mix = {tree.mix, self.copied.get(tree.mix, {"in": {}})["in"].get("b"), *(m.name for m in tree.own_mix)}
            need(
                all(
                    self.toss_of[b].time > (tree.round.time * (not tree.keep) if b in mix else tree.worked)
                    for b, _ in tree.used
                ),
                "row weights precede their root, or coins on points their positions",
            )
        mixes = [(tree.line["stack"], m) for tree in self.trees.values() if tree.keep for m in tree.own_mix]
        need(len({*mixes}) == len(mixes), "commitments of a stack share their row weights")
        twin = not self.once and self.header.get("safeguard", "").startswith("root: ")  # Its stacks share theirs.
        own = [x.row_coins for x in self.trees.values() if not (twin and str(x.keep).startswith("safeguard/"))]
        factors = {(x.line.get("stack", name), frozenset(x.rho or ())) for name, x in self.trees.items()}
        own += [*(rho for _, rho in factors), *self.spent["factors"]]  # A stack has one fold.
        need(sum(map(len, own)) == len(set().union(*own)), "two folds share row weights or factors")
        for runs in (sorted(x) for key, x in self.spent.items() if key[0] == "powers" and x):
            need(
                all(a[1] >= b[0] and a[2] == a[1] - a[0] for a, b in zip(runs, runs[1:]) if a[1] < inf),
                "some words of a fold aren't tested",
            )
        for sheet, first, n in (x for x in self.bit_areas if x[0] in self.committed):
            need(
                any(
                    a <= first and first + n <= b and time > self.committed[sheet]
                    for a, b, time in self.squares_on[sheet]
                ),
                f"bits in {sheet} aren't tested",
            )
        need(
            all(self.spent["bits", name] for name in [x for x in self.committed if x.startswith("words.")][-1:]),
            "the last copy isn't tested as bits",
        )
        need(len(self.spent["y"]) >= len(self.prints) + bool(self.roots), "a fingerprint's point is constant")

    def all_mixes(self):
        """The commitments' row weights, and the coins that these copy."""
        own = {tree.mix for tree in self.trees.values()}
        return own | {self.copied[x]["in"]["b"] for x in own & self.copied.keys()}

    def coins_at(self, view, dims):
        """The different coins that a view names on all cards, directly or through a copy."""

        def at(view, dims):
            return (
                view.get("o", 0)
                + sum(s * i for s, i in zip([view.get("c", 0), *view["s"]], np.indices([self.cards, *dims])))
            ).reshape(self.cards, -1)

        entries = at(view, [n if s else 1 for n, s in zip(dims, view["s"])])
        if line := self.copied.get(view["b"]):
            source = np.zeros((self.cards, self.buffers[view["b"]]["n"]), int)
            np.put_along_axis(source, at(line["out"], line["dims"]), at(view := line["in"], line["dims"]), 1)
            entries = np.take_along_axis(source, entries, 1)
        need(
            view["b"] in self.toss_of and "l" not in view and not self.buffers[view["b"]].get("each"),
            "an opening's weights aren't plain coins",
        )
        return {(view["b"], i) for i in np.unique(entries).tolist()}

    def follow_test(self, line):
        """Each point, row and fold of an opening has a coin of its own."""
        (*others, last), dims, out = line["in"], line["dims"], line["out"]["b"]
        if (first := line["in"][0])["b"] in self.shown_by:
            tree, n = self.shown_by.pop(first["b"])
            coins, tree.rows = self.coins_at(last, dims), prod(dims) // n
            need(
                len(others) == 1
                and self.span(first, dims) == (0, prod(dims))
                and len(coins) == n == dims[-1]
                and not coins & tree.used,
                "points share a coin, or have none",
            )
            need(
                sum(rows for rows, _ in tree.shape[1]) <= tree.rows * (self.cards if tree.across else 1),
                "some rows aren't tested",
            )
            tree.used, self.folds_of[out] = tree.used | coins, tree
        elif tree := self.folds_of.get(last["b"]):
            folds = 1 if tree.code else 2
            if [rows for rows, _ in tree.shape[1]] == [1, 2]:
                tree.joined |= (
                    bool(others) and len(self.coins_at(first, dims) - tree.used) == 2 == self.buffers[out]["n"]
                )
                return
            mix = self.coins_at(others[-1], dims)
            need(
                prod(dims) == folds * tree.rows
                and len(mix) == prod(dims) * (1 if tree.line.get("woven") else self.cards)
                and not mix & tree.used,
                "rows or folds share a weight",
            )
            tree.used, tree.mix, tree.row_coins = tree.used | mix, others[-1]["b"], mix
            if out.startswith("phi."):
                tree.rho = self.coins_at(first, dims)
                tree.joined = len(others) == 2 and len(tree.rho - tree.used) == folds
            else:
                need(
                    self.span(line["out"], dims)
                    == (folds * len(self.stacked[out]), folds * len(self.stacked[out]) + folds),
                    "a fold is left out",
                )
                self.stacked[out].append(tree)
        elif trees := self.stacked.get(last["b"]):
            folds = 1 if trees[0].code else 2
            need(prod(dims) == self.buffers[last["b"]]["n"] == self.span(last, dims)[1], "a fold is left out")
            if not out.startswith("phi."):
                need(self.buffers[out]["n"] == folds == self.span(line["out"], dims)[1], "a fold is left out")
                self.stacked[out] = trees
            self.spent["factors"] += [self.coins_at(first, dims)] * bool(others)
            for tree in trees * bool(others):
                tree.joined = len(self.coins_at(first, dims) - tree.used) == folds and [*map(bool, first["s"])] == [
                    folds > s == 1 for s in last["s"]
                ]
        elif last["b"] == self.tie_line.get("in", {}).get("b"):
            need(
                len(self.coins_at(others[-1], dims)) == self.tie_line.get("points", 2)
                and prod(dims) == self.buffers[last["b"]]["n"],
                "a copy's points share a coin",
            )

    def own_powers(self, line, tree):
        """For a proof's own rows: of the positions and then the outside points past the tail, of the positions on the tail,
        of the outside points on it, and under further coins on what lies ahead of the pad."""
        out, w, (tails, skip) = line["out"]["b"], line["w"], (tree.shape[0], tree.line["skip"])
        if "pos" in line:
            kind = "tail" if "past" in tree.powers else "past"
            first = tree.powers.setdefault("inside", line)
            need(
                (line["t"], line["n"], line["add"]) == (tree.shown, tree.line["n"], False)
                and (line["pos"], w) == (first["pos"], first["w"]),
                "a fold meets other positions",
            )
        elif line["add"]:
            kind = "past"
            need(
                out == tree.powers["inside"]["out"]["b"] and w == tree.powers.setdefault("outside", w),
                "outside points weigh coins",
            )
        elif (kind := "pad" if w == tree.powers.get("outside") else "ahead") == "ahead":
            coins = self.coins_at(w | {"s": [1]}, [line["t"]])
            need(tree.code and not coins & (tree.used | tree.rho), "a rest has no coins of its own")
            tree.used |= coins
            self.spent["factors"].append(coins)
            self.spent["ahead", w["b"], w.get("o", 0)] = tree
        whole = tree.length // (self.cards if tree.line.get("woven") else 1)
        need(
            (line.get("woven"), line.get("share"), line["out"].get("o")) == (tree.line.get("woven"), None, None)
            and line["len"] == dict(past=whole, tail=tails, pad=tails, ahead=skip)[kind],
            "powers aren't laid as the rows are",
        )
        if line["add"] or kind != "past":
            need(tree.powers.setdefault(kind, out) == out, "a fold is tested twice")
        self.spent["own powers", out] = tree, kind

    def written_once(self, line):
        for name in written(line) if line["op"] not in ("buf", "powers") else ():
            need(self.spent.get(("own powers", name), (0, "past"))[1] == "past", "weights of a tail are changed")
        if "v" in line["who"] and line["op"] == "zero":
            self.writes.pop(line["out"], None)
        elif "v" in line["who"] and isinstance(out := line.get("out"), dict) and not out["b"].startswith(("since.", "z.")):
            out, dims = (out, line["dims"]) if "dims" in line else (out | {"s": [1]}, [line.get("len", line.get("n", 1))])
            first, end = self.span(out, dims)
            if met := [x for a, b, x in self.writes[out["b"]] * (not line.get("add")) if a < end and first < b]:
                (own := np.zeros(self.buffers[out["b"]]["n"], bool))[self.places(out, dims)] = True
                need(not any(own[self.places(*x)].any() for x in met), "a term is overwritten")
            self.writes[out["b"]].append((first, end, (out, dims)))

    def follow_last(self, line):
        """The sheet of a last commitment, by the rows that show it. The trail of its weights ends at these."""
        (*others, last), out = (x["b"] for x in line["in"]), line["out"]["b"]
        if out.startswith("shown.") and last in self.committed:
            self.spent["shows", out] = last
        elif last.startswith("shown.") and len(others) == 1 and others[0].startswith("weights."):
            sheet = self.spent.get(("shows", last))
            need(
                sheet
                and sheet not in self.sheet_of.values()
                and self.span(line["in"][0], line["dims"]) == (0, n := self.buffers[sheet]["n"])
                and self.how_many(line["in"][0] | {"c": 0}, line["dims"]) == n == self.buffers[others[0]]["n"]
                and line["in"][1] | {"b": 0} == {"b": 0, "o": (row := self.buffers[last]["n"] // 2) - n, "s": [row, 1]},
                "weights meet another commitment's rows",
            )
            self.sheet_of[others[0]] = sheet
            self.weigh(self.read(line["in"][0], line["dims"]), ("sheet", sheet))
            return True

    def follow_cards(self, line, views):
        """A woven row's value under b takes the cards' weights of the sum-check that left it, on both sides of its test."""
        out, first = line["out"]["b"], line["out"].get("o", 0)
        if line["op"] == "eq":
            self.spent["eq", out] = line
        elif out.startswith("weights.") and views[1:]:
            self.spent["term by", views[1]["b"]] = views[-1], ("left at", views[-1]["b"], first) in self.spent
            self.spent |= {("left at", x["b"], first): True for x in views if x.get("c") == 1}  # also ahead of a hand-over
        elif (tree := self.spent.get(("own powers", out), [0])[0]) and tree.line.get("woven") and self.cards > 1:
            (b, *_), card, (own, left) = views, views[-1], self.spent.get(("term by", tree.mix), ({}, False))
            eq, point = (self.spent.get(("eq", x["b"]), {"n": 1, "r": {}}) for x in (card, b))
            need(
                (eq["n"], card.get("c"), card.get("o"), any(card["s"])) == (self.cards, 1, None, False)
                and (r := eq["r"]["b"]).startswith("r.")
                and 2 ** (self.buffers[r]["n"] - eq["r"].get("o", 0)) == self.cards
                and own | {"s": card["s"]} == card
                and not any(own["s"])
                and left
                and (point["r"].get("b") == r or self.buffers[b["b"]]["n"] == 1),
                "a woven row's values miss their point",
            )
            tree.at_point = True

    def follow_pad(self, line, x):
        """Each kind of powers meets its own columns of the folded rows, all under the same coins."""
        dims, out = line["dims"], line["out"]
        if (found := self.spent.get(("own powers", x["b"]))) and out["b"] != x["b"]:
            (tree, kind), (skip, tails) = found, (found[0].line["skip"], found[0].shape[0])
            first, end = dict(
                past=(tails, self.buffers[x["b"]]["n"]), tail=(0, tails), pad=(skip, tails), ahead=(0, skip)
            )[kind]
            last, folds = not out["b"].startswith("weights."), 1 if tree.code else 2
            rows, coins = (line["in"][0], out) if last else (out, line["in"][0])
            need(
                self.span(x, dims) == (first, end)
                and self.how_many(x | {"c": 0}, dims) == end - first
                and self.how_many(rows | {"c": 0}, dims) == prod(dims) == folds * (end - first)
                and len(line["in"]) == 2
                and line["scale"] == (-1 if last else 1)
                and line["add"] == bool(tree.terms or not last)
                and kind not in tree.terms,
                "a fold's weights miss its columns",
            )
            tree.terms[kind] = rows["b"], rows.get("o", 0) - first, rows["s"][0] * (folds - 1), self.span(rows, dims)
            need(
                tree.rho == self.coins_at(coins, dims) if not last else tree.powers.setdefault("gap", out) == out,
                "a fold's parts have other coins",
            )
        elif (tree := self.spent.get(("ahead", x["b"], x.get("o", 0)))) and x is line["in"][-1]:
            (rho, mix, _), points = line["in"], tree.line["points"]
            need(valued := self.spent.get(("valued in", tree.mix)), "rows' values aren't joined")
            (values, (first, end)), copy = valued, self.copied.get(mix["b"])
            need(
                out["b"] == values
                and (line["scale"], line["add"]) == (-1, True)
                and self.coins_at(rho, dims) == tree.rho
                and (dims[-1], x["s"], mix["s"]) == (points, [0, 1][-len(dims) :], [1, 0][-len(dims) :])
                and (own := self.span(out, dims))[1] - own[0] == prod(dims) == self.how_many(out, dims)
                and (own[1] <= first or end <= own[0])
                and not mix.get("o")
                and (self.cards == 1 or mix.get("c") == prod(dims) // points)
                and copy
                and [y["op"] for y in self.makers[mix["b"]]] == ["zero", "copy"]
                and self.coins_at(copy["in"], copy["dims"]) == tree.row_coins
                and prod(copy["dims"]) == tree.rows <= self.cards * prod(dims) // points
                and "rest" not in tree.terms,
                "a rest doesn't lie beside its rows' values, or isn't folded as they are",
            )
            tree.terms["rest"] = None

    def check_pads(self):
        for tree in (tree for tree in self.trees.values() if tree.shape[1] and not tree.keep):
            need(
                vars(tree).get("at_point")
                or not tree.line.get("woven")
                or self.cards == 1
                or ("valued", tree.mix) not in self.spent,
                "a woven row's values miss their point",
            )
            need(
                {*tree.terms} == {"past", "tail", "pad", *["ahead", "rest"] * bool(tree.code)},
                "a fold isn't tested on its tail, pad or rest",
            )
            (sheet, _, _, (first, end)), tail = tree.terms["past"], tree.terms["tail"]
            need(
                all(tree.terms[kind][:3] == tail[:3] for kind in {"pad", "ahead"} & tree.terms.keys())
                and (
                    tree.terms["past"][:3] == tail[:3]
                    if "gap" in tree.powers
                    else sheet == tail[0] and (tail[3][1] <= first or end <= tail[3][0])
                ),
                "a pad's weights miss the end of the folded tail",
            )
            if values := self.spent.get(("valued in", tree.mix)):
                need(
                    self.committed.get(self.sheet_of.get(values[0]), inf)
                    < min(self.toss_of[b].time for b, _ in tree.row_coins),
                    "rows' values are committed after the random row weights",
                )

    def count_single_folds(self):
        """For each draw of positions, the agreement with the least error. A running fold's row weights follow one toss after the other."""
        need(
            all(
                self.buffers[m.name]["n"] == 2 * rows * self.cards
                for tree, rows in self.two_folds
                for m in tree.own_mix
            ),
            "kept rows need two folds",
        )
        need(
            all(
                tree.line["z"]["b"] in self.at_outside
                for tree in self.trees.values()
                if tree.code and tree.shape[1] and not tree.running
            ),
            "a fold isn't tested at its outside points",
        )
        trees = [tree for tree in self.trees.values() if tree.code and (tree.shape[1] or tree.running)]
        for tree in trees:
            [tree.toss] = {id(r): r for r in (self.toss_of[m.name] for m in tree.own_mix)}.values()
        running = sorted((tree for tree in trees if tree.running), key=lambda tree: tree.toss.time)
        need(
            len({(id(tree.toss), tree.line["stack"]) for tree in running}) == len(running),
            "two parts of the running fold share a toss",
        )
        for draw in {id(tree.draw): tree.draw for tree in trees}.values():
            groups = [[tree] for tree in trees if tree.draw is draw and not tree.running]
            groups += [
                [tree for tree in running if tree.line["stack"] == x]
                for x in {tree.line["stack"] for tree in running if tree.draw is draw}
            ]

            def folds(miss):
                for group in groups:
                    (n, k, t), points = group[0].code, group[0].line.get("points", 2)
                    yield group, *onefold.errors(
                        n, k, miss ** (1 / t), tuple(range(len(group))), PRIME, points * log2(PRIME / (2 * k)), True
                    )

            least = max(sqrt(k / n) ** t for n, k, t in (group[0].code for group in groups))
            miss = min(
                (least * 2 ** (i / 16) for i in range(1, 64)),
                key=lambda x: max(x, draw.positions) / 2**draw.bits
                + sum(sum(e) / 2 ** group[0].toss.bits for group, _, e in folds(x)),
            )
            draw.positions = max(miss, draw.positions)
            for group, sample, each in folds(miss):
                group[0].round.error += sample
                self.kinds["samples"].append(sample)
                for tree, error in zip(group, each):
                    tree.toss.error += error
                    self.kinds["running fold" if tree.running else "one fold"].append(error)
