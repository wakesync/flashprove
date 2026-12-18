# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Binary roots and fingerprints (spec/PROTOCOL.md, section 5)."""

from collections import Counter
from math import ceil, inf, log2, prod, sqrt
from types import SimpleNamespace

from plan import onefold
from plan.audit.common import PRIME, SLACK, Mark, need
from plan.binary import growth


class Binary:
    def on_bitcommit(self, line):
        n, at, rate = line["n"], line["tails"], self.cards * line["len"] / line["n"]
        alpha = (1 + 1 / SLACK) * sqrt(rate)
        need(alpha < (1 + rate) / 2 < 1, "the radius is that of unique decoding")
        need(
            line["tree"] not in self.roots and 3 <= line["points"] <= 8 and n % 256 == 0 and n <= 2**29,
            "a root has another's name, or sizes out of bounds",
        )
        root = self.roots[line["tree"]] = SimpleNamespace(
            line=line,
            alpha=alpha,
            members=(alpha - rate) / (alpha**2 - rate),
            points=(SLACK + 1) ** 3 / 3 * n / (rate - 1 / n),
            fold=None,
            opened=False,
        )
        self.on_work({"bits": 0})
        root.sampled = self.rounds[-1]
        islands = line.get("islands", [])
        for name, island in zip(line["pieces"][len(line["pieces"]) - len(islands) :], islands):
            need(
                self.roots[island["tree"]].fold["out"] == name and name not in self.committed,
                "an island holds another row",
            )
            self.under[name], self.committed[name] = (root, tuple(island["at"])), self.time
        rooms = sorted((x, x + island["room"]) for island in islands for x in island["at"])
        need(all(a[1] <= b[0] for a, b in zip([(0, at), *rooms], [*rooms, (line["len"], 0)])), "islands overlap")
        for k, name in enumerate(line["pieces"][: len(line["pieces"]) - len(islands)]):
            is_table = self.buffers[name]["kind"] == "planes"
            need(name not in self.hashed and name not in self.committed, "a piece is committed twice")
            self.under[name], (self.hashed if is_table else self.committed)[name] = (root, at), self.time
            at += 64 * ceil(self.buffers[name]["n"] * (4 if is_table else 16) / 2**15)
        if "cuts" in line:
            root.cuts, areas, done = {}, [(0, 64 * line["tails"])], Counter()
            for k, S, A, first, end, u, *at in line["cuts"]:
                name = line["pieces"][k]
                slices = (
                    self.buffers[name]["n"]
                    * (4 if self.long and name not in self.hashed else 1)
                    // (2 * S * A)
                    * ceil((end - first) / 2**u)
                )
                areas += [
                    (x, x + (slices * n << i + u))
                    for i, x in enumerate(at)
                    if (n := A >> i if i + 1 == len(at) else A >> i & 1)
                ]
                largest = 2 ** (u + min(len(at) - 1, A.bit_length() - 1))
                need(
                    all(x % 2 ** (i + u) == 0 for i, x in enumerate(at))
                    and all(64 * x % largest == 0 for room in rooms for x in room),
                    "blocks are out of line",
                )
                need(done[name] == first and end <= S, "a long place isn't cut in order")
                root.cuts[tuple(at)], done[name] = (name, S, A, first, end, u), end
            need(
                all(done[name] == S for name, S, *_ in root.cuts.values())
                and len(done) == len(line["pieces"]) - len(islands),
                "some words lie nowhere",
            )
            need(all(a[1] <= b[0] for a, b in zip(sorted(areas), sorted(areas)[1:])), "blocks overlap")
            at = ceil(max(areas)[1] / 64)
            for start, end in rooms:
                at += (end - start) * (at > start)
        need(at <= line["len"] if "islands" in line else at == line["len"], "the pieces don't add up to len")

    def on_parities(self, line):
        code = line["planes"]["b"], line["rows"]
        self.first_name[line["out"]] = name = next(
            (name for name, known in self.codes.items() if known == code), line["out"]
        )
        self.codes[name] = code

    def on_bitproduct(self, line):
        shared = [line[key] for key in ("b", "b2", "d", "c1") if key in line]
        factors, names = len(shared) + 1, [*shared, *(t["c"] for t in line["tables"])]
        if "c1" in line:  # The tables have parts of one list.
            names, parts = names[:factors], sorted((t["c0"], t["c0"] + t["J1"] * t["J2"]) for t in line["tables"])
            need(
                all(t["c"] == names[-1] for t in line["tables"])
                and all(x[1] <= y[0] for x, y in zip(parts, parts[1:])),
                "two chunks share a polynomial",
            )
            shared = names
        tick = self.ticks[-1]
        plain = [
            t["planes"] for t in line["tables"] if any(t["planes"] == copy for copy, _ in tick.copies.values())
        ]  # the last copy
        need(plain or not hasattr(tick, "printed"), "a tick has two fingerprints")
        need(
            not plain or len(line["tables"]) == 1 and plain[0] in self.packs.values(),
            "a copy has a fingerprint ahead of its tick",
        )
        for i, name in enumerate(names):
            need(
                self.coins[name][1].time > self.hashed[plain[0] if plain else tick.Y],
                "a fingerprint's coins come before root A",
            )
            need(
                self.spent.setdefault(("polynomials", name), (self.time, i)) == (self.time, i),
                "a fingerprint's coins aren't its own",
            )
            need(
                self.coins[name][1] is self.coins[names[0]][1] and self.buffers[name]["each"] == (i >= len(shared)),
                "c must differ by card, in b's toss",
            )
        self.coins[line["b"]][1].error += factors * 2**-128
        self.prints.append(
            f := SimpleNamespace(
                tick=tick, plain=bool(plain), scales=set(), most=growth(factors + 1, 64 * factors + 64) * 128**factors
            )
        )
        keys = {key: line.get(key) for key in ("b", "b2", "run", "d", "c1")}
        f.tables = [
            SimpleNamespace(
                **{"c0": 0} | t, **keys, on_a={keys["b"], keys["b2"]} - {None}, tick=tick, scales=f.scales, runs=[]
            )
            for t in line["tables"]
        ]
        if not plain:
            tick.printed, tick.scales = f.tables, f.scales
        for t in f.tables:
            need(t.J1 * t.A * t.J2 * t.R == self.buffers[t.planes]["n"], "a fingerprint leaves out some bits")
            t.code = [
                [slot * len(form) + i for i, c in enumerate(form) if c % 2]
                for slot in range(getattr(t, "slots", 0))
                for form in t.forms
            ]
            t.code += [[]] * (-len(t.code) % 4)
            need(plain or t.planes in tick.R, "a fingerprint reads a table that doesn't tick")
            self.printed[t.c, t.c0], t.mark = t, Mark("rule", (t.c, t.c0), self.coins[t.c][0])
            self.late |= {} if plain else {t.L: t}

    def root_of(self, line):
        root, line = self.roots[line["tree"]], line | {
            "pieces": [self.first_name.get(name, name) for name in line["pieces"]]
        }
        need(
            all(line[key] == root.line[key] for key in ("n", "len", "tails", "label", "pieces") if key in line),
            "a root is read in two ways",
        )
        return root

    def on_bitfold(self, line):
        masks, weights = line["masks"], line["maskw"]
        need(self.spelled.get(masks["b"]) in self.committed, "the masks aren't committed yet")
        need(
            self.dense.setdefault(weights["b"], masks["b"]) == masks["b"] and masks.get("o") == weights.get("o"),
            "the weights are other masks'",
        )
        self.secrets.for_rounds(masks, 54)
        self.binary_phi[line["phi"]["b"]] = self.time
        for degree in 1, 6, 6:
            self.on_work(line, degree / 2**127)
        for root in map(self.root_of, line["roots"]):
            root.tosses = self.rounds[-2:]
        for fold in line["roots"]:
            root = self.root_of(fold)
            need(not root.fold and fold["out"] not in self.committed, "a root is folded twice, or too late")
            root.fold, pieces = fold, {self.under[name][1]: name for name in root.line["pieces"]}
            for term in fold["terms"]:
                if "w" in term:
                    need(
                        self.dense.pop(term["w"], None)
                        == pieces[tuple(at) if isinstance(at := term["at"], list) else at],
                        "these aren't the final weights of that folded row",
                    )
                else:
                    S = term["shape"][1] * term["R"] // 2
                    piece, *cut = root.cuts[tuple(x * (1 if "bits" in term else 64) for x in term["at"])]
                    need(
                        cut == [S, term["shape"][0], *term.get("words", [0, S]), term.get("bits", 6)],
                        "a table is cut in two ways",
                    )
                    own = {key: x for key, x in term.items() if key not in ("at", "words", "bits")}
                    parts = [
                        x.get("words", [0, S])
                        for x in fold["terms"]
                        if {key: y for key, y in x.items() if key not in ("at", "words", "bits")} == own
                        and root.cuts[tuple(y * (1 if "bits" in x else 64) for y in x["at"])][0] == piece
                    ]
                    need([0, *(x[1] for x in parts)] == [*(x[0] for x in parts), S], "a term leaves out some words")
                    if cut[2] == 0:
                        self.weigh_words(term, piece)

    def on_bitend(self, line):
        masks, weights, root = line["masks"], line["maskw"], self.roots[line["tree"]]
        need(
            self.spelled.get(masks["b"]) in self.committed and self.spelled.get(line["out"]) in self.committed,
            "masks or row aren't committed yet",
        )
        need(
            self.dense.setdefault(weights["b"], masks["b"]) == masks["b"] and masks.get("o") == weights.get("o"),
            "the weights are other masks'",
        )
        need(
            self.dense.get(line["weights"]) == line["out"] == root.fold["out"] and line["len"] == root.line["len"],
            "it ends another row",
        )
        need({*line["trees"]} == {*self.roots} and all(x.opened for x in self.roots.values()), "a root is left out")
        self.secrets.for_rounds(masks, 27 * line["blocks"])
        self.binary_phi[line["phi"]["b"]], self.ended = self.time, line
        for degree in [1] + [6] * line["blocks"]:
            self.on_work(line, degree / 2**127)

    def on_bitweigh(self, line):
        terms = {name: [x for x in root.fold["terms"] if "w" not in x] for name, root in self.roots.items()}
        plain = lambda terms: [{key: y for key, y in x.items() if key not in ("places", "draw")} for x in terms]
        need(
            {x["tree"]: plain(x["terms"]) for x in line["roots"]} == {name: plain(x) for name, x in terms.items() if x},
            "the end weighs other terms than the folds",
        )
        for own, late in (pair for x in line["roots"] for pair in zip(terms[x["tree"]], x["terms"])):
            drawn = "draw" in late and Mark("draw", late["draw"]["bytes"], 0) in self.read(own["places"], n=inf)
            need(drawn or late == own, "the end reads other places")
        need((line["out"], line["tree"]) == (self.ended["weights"], self.ended["tree"]), "the end weighs another row")
        self.ended = None

    def weigh_words(self, term, piece):
        source, code = self.codes.get(piece, (piece, []))
        t, [tick] = self.printed[term["c"], term.get("c0", 0)], [tick for tick in self.ticks if source in tick.R]
        need(
            all(term.get(key) == getattr(t, key) for key in ("b", "b2", "run", "c1", "d", "A", "J2")),
            "words and bits have different weights",
        )
        need(
            term["R"] == (len(code) or tick.R[source]) <= t.R and code == t.code, "words and bits are laid differently"
        )
        need(
            t.planes == (tick.copies.get(source, [0])[0] if "places" in term else source),
            "a table is held to other words",
        )
        t.runs.append((term["from"], term["from"] + term["count"]))
        t.scales.update(self.read(term["scale"]))
        self.weigh({t.mark} | (self.read(term["places"], n=inf) if "places" in term else set()), ("words", piece))

    def on_bitopen(self, line):
        from plan.moves.roots import counted

        root, its_round = self.root_of(line), self.rounds[-1]
        need(
            root.fold and not root.opened and line["weights"] == root.fold["weights"],
            "a root must be opened once, after its fold",
        )
        need(
            its_round.time > self.committed.get(self.spelled.get(root.fold["out"], root.fold["out"]), inf),
            "positions come before the folded row",
        )
        need(self.cards * line["tails"] >= line["t"] + 2 * root.line["points"] + 4, "the tails are too short")
        root.opened = [line[key] for key in ("n", "t", "cell", "tails", "first")]
        n, k, t, cell = line["n"], self.cards * line["len"], line["t"], line["cell"]
        need(cell >= 4 and cell.bit_count() == 1 and n % cell == 0 and t <= n // cell, "the cells don't fit")
        shape, most = ((0, 0, 0, 1, 1, 1), 2**127, root.line["points"] * log2(2**127 / k)), t / 2 * log2(n / k)
        folds = lambda miss: onefold.errors(n, k, miss ** (1 / t), *shape)
        miss = 2 ** -(
            tested := onefold.tested(n, k, t, int(most) - 3, (its_round.bits, root.tosses[0].bits), *shape) if most >= 67 else most - 1
        )  # as in the kernel's schedule
        kernel = counted(n, k, t, tested, root.line["points"]) if most >= 67 else (0, 0)
        its_round.positions = max(its_round.positions, miss)
        root.sampled.error += (
            folds(miss)[0] + 2**40 * (k / 2**127) ** root.line["points"]
        )  # The list has under 2^20 members.
        for toss, error in zip(root.tosses, map(max, folds(miss)[1], kernel)):
            toss.error += error
            self.kinds["binary folds"].append(error)
        self.kinds["binary samples"].append(folds(miss)[0])
        self.on_work(line, 2**-127)
        self.dense[line["weights"]], self.binary_phi[line["phi"]["b"]] = root.fold["out"], self.time

    def on_lift(self, line):
        name, marks = line["in"]["b"], self.read(line["in"])
        if name in self.dense and self.span(line["in"], n=line["n"]) == (0, self.buffers[name]["n"]):
            marks = {Mark("dense", self.dense.pop(name), 0)}
        elif name in self.binary_phi:
            [self.end] = marks = {Mark("end", name, self.time)}
        self.write(marks | self.read(line["w"], n=128), line["out"], n=line["n"])

    def on_unpack(self, line):
        name, marks = line["in"]["b"], self.read(line["in"])
        if self.span(line["in"], n=line["n"]) != (0, self.buffers[name]["n"]):
            return
        if name in self.dense:
            marks = {Mark("dense", self.dense[name] if line["who"] == "p" else self.dense.pop(name), 0)}
        elif self.long and name in self.binary_phi:
            [self.end] = marks = {Mark("end", name, self.time)}
        elif line["who"] == "p" and name not in self.toss_of:
            need(
                line["out"]["b"] not in self.committed and name not in self.spelled,
                "an element's bits are laid twice, or too late",
            )
            self.spelled[name] = line["out"]["b"]
            self.spent["spelled at", name] = self.span(line["out"], n=128 * line["n"])
        self.write(marks, line["out"], n=128 * line["n"])

    def check_binary(self):
        need(not self.once, "binary roots have no salts")
        need(getattr(self, "ended", 1) is None, "the roots need their end")
        need(all(root.opened for root in self.roots.values()) and not self.dense, "the binary equation has terms left")
        [(phi, time)] = self.binary_phi.items()
        need(self.end and self.end.name == phi and self.end.time > time, "the binary equation isn't tested at its end")
        self.at_end_time = max(
            self.committed[sheet] for coin in self.at_end - {self.end} for _, sheet in self.reach[coin]
        )
        sheets, summed = [], [self.check_spelled(*x) for x in self.spelled.items()]
        for f in self.prints:
            tick, [scale] = f.tick, f.scales
            [N] = self.reach[scale]
            need(
                scale.time > (fixed := self.committed[N[1]]) and N not in sheets,
                f"{tick.tag}: N has no later coin of its own",
            )
            held = self.rules_on(N, *(("words" if f.plain else "table", t.planes) for t in f.tables), after=fixed)
            need(held, f"{tick.tag}: N isn't held to the tables")
            summed.append(self.check_parities(f, N[1], scale, held))
            sheets.append(N)
            for t in f.tables:
                starts, ends = zip(*sorted(t.runs))
                if f.plain:  # One term has b, c and the point on its places, and d and the point on its words.
                    points = [
                        {m for m in on_word if m.name != t.d}
                        for on_place, on_word in self.plain_terms[t.planes]
                        if on_place & {*held}
                        and {*t.on_a, t.mark.name, t.c1} - {None} <= {m.name for m in on_place}
                        and t.d in {m.name for m in on_word}
                        and on_place > {m for m in on_word if m.name != t.d}
                    ]
                    need(
                        len(points) == 1 and points[0] and all(m.time > fixed for m in points[0]),
                        f"{tick.tag}: N's point comes before its root",
                    )
                elif t.planes not in self.blank():
                    wa, wl = tick.points[t.planes]
                    need(
                        wl and all(m.time > fixed for m in wl) and {m.name for m in wa - wl} == t.on_a,
                        f"{tick.tag}: N's point comes before root C",
                    )
                    need(
                        not t.c1 or ("table", t.planes) in self.reach[Mark("vector", t.c1, self.coins[t.c1][0])],
                        f"{tick.tag}: the cards have no polynomials",
                    )
                need(
                    (0, *ends) == (*starts, t.J1 * t.A * t.J2),
                    f"{tick.tag}: not every place of {t.planes} meets its words once",
                )

        [coin] = self.at_end - {self.end}
        [T] = self.reach[coin]
        elements = len(self.prints) + sum(
            x["n"] * (self.cards if x.get("each") else 1) for x in map(self.buffers.get, self.spelled)
        )
        self.check_digits(T[1], coin, growth(3, 128) * 128**2 * elements)
        common = {m for m in set.intersection(*summed) if m.time > self.committed[T[1]]}
        need(
            common & {*self.rules_on(T)} and self.at_point(common),
            "the end leaves out some terms of the binary equation",
        )

    def at_point(self, marks):
        """Whether both variables of a point from after T are among them."""
        late = (m for m in marks if m.time > self.at_end_time)
        return {3, 128} <= {self.spent.get(("point", m.name, (i, i + 1))) for m in late for i in (0, 1)}

    def marks_of(self, line):
        return set().union(
            *(self.read(x, line["dims"]) for x in ([line["in"]] if line["op"] == "copy" else line["in"]))
        )

    def check_spelled(self, name, sheet):
        """Its area has two terms: its weights, and its test as bits, behind T. Returns the marks of the first."""
        start, end = area = self.spent["spelled at", name]
        terms = [x for x in self.terms[sheet, 1] if self.area(x)[0] < end and start < self.area(x)[1]]
        need(
            area in self.bits_in(sheet)
            and [*map(self.area, terms)] == [area] * 2
            and prod(terms[0]["dims"]) == end - start
            and {m for m in self.marks_of(terms[0]) if m.kind == "dense"} == {Mark("dense", name, 0)}
            and any(x["s"] == [0, 1] and self.at_point(self.read(x, terms[0]["dims"])) for x in terms[0]["in"])
            and sum(Mark("dense", name, 0) in self.marks_of(x) for x in self.terms[sheet, 1]) == 1
            and self.reach[Mark("dense", name, 0)] == {("sheet", sheet)}
            and all(m.time > self.at_end_time for m in self.marks_of(terms[1])),
            f"{name} isn't weighed as bits",
        )
        return self.marks_of(terms[0])

    def check_parities(self, f, sheet, scale, held):
        """That the binary coin weighs only the lowest of some digits, which are bits and spell N's reduction."""
        spelled = [self.spent["spelled at", name] for name, x in self.spelled.items() if x == sheet]
        [(start, end)], count = (x for x in self.bits_in(sheet) if x not in spelled), 128 // self.cards
        width, bits = (end - start) // count, sum(32 * self.cards * self.buffers[t.planes]["n"] for t in f.tables)
        halves = [x for x in self.terms[sheet, 1] if x.get("scale") == 2 and x["dims"] == [count] and width == 1]
        if halves:  # Their bits lie in a later sheet, and spell a signed number.
            [half] = halves
            [(bits_sheet, room)] = [
                self.widths[sheet, a] for a, b, _ in self.ranged[sheet] if (a, b) == self.area(half)
            ]
            spelling = {
                *self.rules_on(("sheet", sheet), ("sheet", bits_sheet), after=self.committed[bits_sheet], kind="vector")
            }
            others = [x for x in self.terms[sheet, 1] if x is not half and self.area(x) == self.area(half)]
            need(
                bits_sheet in self.squared
                and len(others) == 1
                and all(self.read(view, others[0]["dims"]) & spelling or view["s"] == [0] for view in others[0]["in"]),
                "N's halves aren't held to their bits",
            )
        need(f.most * bits < 2 ** (room if halves else width) < PRIME // 4, "N's digits can wrap")
        terms = [x for x in self.terms[sheet, 1] if self.area(x)[0] < end and start < self.area(x)[1]]
        need(
            [*map(self.area, terms)] == [(start, end), (start, end - width + 1), (start, end)],
            "N's digits have other terms than they should",
        )
        numbers, lowest, squares = terms
        need(
            all(m.time > self.at_end_time for view in squares["in"] for m in self.read(view, squares["dims"])),
            "N's parities are tested as bits before T is fixed",
        )
        need(
            all((x["dims"][0], x["out"]["s"][0], x["scale"]) == (count, width, 1) for x in (numbers, lowest)),
            "N's digits are read in two ways",
        )
        need(
            all(half["in"] == [numbers["in"][0] | {"s": [1]}] and half["out"]["s"] == [1] for half in halves),
            "N's halves have other coins than its parities",
        )
        self.tell_apart(numbers["in"][:1], [count], sheet)
        coins, powers = numbers["in"]
        [on_N] = [
            self.read(x["in"], x["dims"])
            for x in self.terms[sheet, 1]
            if x["op"] == "copy" and self.read(x["in"], x["dims"]) & {*held}
        ]
        need(
            powers["b"] in self.doublings
            and powers["s"] == [0, 1][: len(powers["s"])]
            and self.read(coins, [count]) <= on_N,
            "the digits don't spell N",
        )
        weighed = [x for x in self.terms[sheet, 1] if scale in self.marks_of(x)]
        need(weighed == [lowest], "the binary coin doesn't weigh N's lowest digits alone")
        return self.marks_of(lowest)

    def check_digits(self, sheet, on_phi, most):
        """Beside their test as bits, T's digits have two terms: one on their numbers and one on the lowest."""
        need(len(areas := list(self.bits_in(sheet))) == 1, "T's digits aren't tested as bits")
        (start, end), count, terms = areas[0], 128 // self.cards, self.terms[sheet, 1]
        width = (end - start) // count
        need(most < 2**width < PRIME, "T's digits can wrap")
        need(
            [*map(self.area, terms)] == [(start, end), (start, end - width + 1), (start, end), (0, start)],
            "T's sheet has other terms than it should",
        )
        numbers, lowest, _, on_T = terms
        for line in numbers, lowest:
            need((line["dims"][0], line["out"]["s"][0], line["scale"]) == (count, width, 1), "T's digits are read in two ways")
            self.tell_apart(line["in"][:1], [count], sheet)
        coins, powers = numbers["in"]
        need(
            powers["b"] in self.doublings
            and powers["s"] == [0, 1]
            and self.read(coins, [count]) <= self.read(on_T["in"], on_T["dims"]),
            "the digits don't spell T",
        )
        need(
            min(m.time for m in self.read(on_T["in"], on_T["dims"])) > self.committed[sheet],
            "T's point comes before its root",
        )
        need(
            {3, 128}
            <= {
                self.spent.get(("point", m.name, (i, i + 1)))
                for m in self.read(on_T["in"], on_T["dims"])
                for i in (0, 1)
            },
            "T's point is constant",
        )
        need(lowest["in"][0]["b"] == on_phi.name, "the lowest digits aren't phi's")

    def area(self, line):
        return self.span(line["out"], line["dims"])

    def bits_in(self, sheet):
        """The areas in which x^2 - x joins for every word."""
        if ("bits in", sheet) not in self.spent:
            self.spent["bits in", sheet] = [*self.tested_bits(sheet)]
        return self.spent["bits in", sheet]

    def tested_bits(self, sheet):
        for line in self.terms[sheet, 2]:
            self.tell_apart(line["in"], line["dims"], sheet)
            start, end = self.area(line)
            if end - start == prod(line["dims"]) and any(
                x == line | {"out": line["out"] | {"b": x["out"]["b"]}, "scale": -1} for x in self.terms[sheet, 1]
            ):
                yield start, end

    def tell_apart(self, views, dims, sheet):
        """These coins are later than the sheet and serve no other such test. Their product differs for every card and index."""
        sizes, covered = [self.cards, *dims], set()
        for x in views:
            need(
                x["b"] in self.coins and self.coins[x["b"]][1].time > self.committed[sheet] and "l" not in x,
                f"a test of {sheet} has no fresh coins",
            )
            (start, end), used, least = self.span(x, dims), self.spent["tests", x["b"]], 1
            need(all(b <= start or end <= a for a, b in used), f"a test of {sheet} shares its coins")
            used.append((start, end))
            for step, n, i in sorted(
                zip([inf if self.buffers[x["b"]].get("each") else x.get("c", 0), *x["s"]], sizes, range(len(sizes)))
            ):
                if n > 1 and step:
                    need(step >= least, f"a test of {sheet} repeats a coin")
                    least, covered = step * n, covered | {i}
        need(len(covered) == sum(n > 1 for n in sizes), f"a test of {sheet} adds some words under one coin")
