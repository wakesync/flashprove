# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Marks on entries, and how lines of arithmetic pass them on (spec/MACHINE.md, sections 2 and 3)."""

from functools import partial
from math import inf, prod

from plan.audit.common import ADVICE, COINS, OPEN, PRIME, TOLD, Mark, factors, named, need, pad, spots, written


class Values:
    # Entries and their marks

    def span(self, view, dims=(), n=1):
        steps = [s * (d - 1) for s, d in zip(view.get("s", ()), dims)] + [view.get("c", 0) * (self.cards - 1)]
        if "l" in view:
            steps.append(view["ls"] * self.longest.get(view["l"]["b"], 2**32))
        start = view.get("o", 0)
        return start + sum(s for s in steps if s < 0), start + sum(s for s in steps if s > 0) + n

    def read(self, view, dims=(), n=1):
        name, (start, end) = view["b"], self.span(view, dims, n)
        marks = self.read(view["l"], dims) if "l" in view else set()
        if name in self.coins:
            time, its_round = self.coins[name]
            its_round.joins.add((name, start))
            own = (
                end - start == 1
                and not any(view.get("s", ()))
                and (name, start) not in self.on_cards
                or self.buffers[name]["kind"] == "bits"
                and self.buffers[name].get("each")
            )
            marks.add(Mark("rule", (name, start), time) if own else Mark("vector", name, time))
            if end - start == 2:  # perhaps a scalar for each side
                marks.add(Mark("pair", (name, start), time))
        return marks.union(*(m for (a, b), m in self.marks[name].items() if a < end and start < b))

    def write(self, marks, view, dims=(), n=1):
        need(
            self.reads_open
            or all(m.kind != "open" or m.time == self.time for m in marks)
            or self.line["who"] == "p"
            or self.line["op"] == "sumcheck",
            "a public operand's term is closed with what the prover chose",
        )
        if view["b"].startswith("phi."):
            return self.tested(marks)
        self.marks[view["b"]].setdefault(self.span(view, dims, n), set()).update(marks)

    def trees_in(self, marks):
        return [self.trees[m.name] for m in marks if m.kind in ("positions", "columns")]

    def weigh(self, marks, target):
        for mark in marks:
            self.reach[mark].add(target)

    def tested(self, marks):
        """These marks meet in a number that the verifier tests."""
        for mark in (m for m in marks if m.kind == "late phi"):
            self.primes[mark.name].closing = marks - {mark}
        self.at_end |= marks if self.end in marks else set()
        self.tied |= marks if self.tie in marks else set()
        self.on_told |= marks if TOLD in marks else set()
        for mark in (m for m in marks if m.kind == "samples"):
            self.joined[mark] |= marks
        for tree in self.trees_in(marks):
            tree.mixes.update(m for m in marks if m.name in self.coins and m.time < tree.worked)
            tree.tested |= {tree.answers, tree.columns} <= marks and any(
                m.kind in COINS and m.time > tree.worked for m in marks
            )

    def outs(self, line):
        if line["op"] not in OPEN:
            keys = "op", "out", "bufs", "writes", "L", "claims"
            return {*written({key: x for key, x in line.items() if key in keys})} & self.buffers.keys()
        lists = {*named(line["out"].get("l", ()))} if isinstance(line.get("out"), dict) else set()
        keys = "out", "constant", "depth", "parent", "last"
        return {name for key in keys for name in named(line.get(key, ()))} - lists & self.buffers.keys()

    def note_open(self, line):
        """An honest yes shows that the verifier closes such a buffer's term with its true value, unless the closing reads what the prover chose."""
        op, outs = line["op"], self.outs(line)
        if op in ("sumcheck", "lanes", "open", "commit", "given"):
            self.open |= {
                named(line[key])[0] for key in ("r", "coef", "maskw", "pos", "z") if key in line
            } - self.closed
        self.reads_open = op in OPEN and ({*named(line)} & self.buffers.keys()) - outs <= self.open
        self.note_public(line, outs)
        if op == "gram":
            outs -= {name for claim in line["claims"] for key in ("wa", "wl") for name in named(claim[key])}
        self.keep_apart(line, outs)
        if self.reads_open and not (self.once and line["who"] == "p" and min(outs, default="").startswith("copy.")):  # which is advice
            for name in outs if op != "const" or len(line["data"]) < 3 else ():
                self.makers[name].append(line)
                self.made_at[id(line)] = self.time
                if op == "sum" and line["who"] == "v":
                    self.own_sums[name].append(line)
            self.open |= outs - self.closed
        else:
            self.open -= outs
            self.closed |= outs

    def is_public(self, view, dims=()):
        """Whether a simulator gets it from the index, constants, the layout and coins."""
        entries = self.unhidden.get(view["b"], self.is_class)
        if entries is True or not entries or len(dims) != len(view.get("s", "?")) or "l" in view:
            return entries is True
        return entries.issuperset(range(*self.span(view, dims)))

    def note_public(self, line, outs):
        op, known = line["op"], {}
        if op in ("sumcheck", "lanes"):
            entries, at = set(), line["coef"].get("o", 0)
            for s in line.get("summands", [{"in": [{"secret": True}], "dims": []}]):
                secrets, dims = [x for x in s["in"] if x.get("secret")], [d["n"] for d in s["dims"]]
                if sum(x.get("pow", 1) for x in secrets) > 1 or all(
                    x in secrets or self.is_public(x, dims) for x in s["in"]
                ):
                    entries.update(range(at, at + len(secrets)))
                at += len(secrets)
            entries = {i for i in entries if self.alike(line, {"b": line["coef"]["b"], "o": i, "s": []})}
            known = {line["r"]["b"]: True, line["coef"]["b"]: entries}
            if "maskw" in line:  # Coins alone decide what it adds.
                known[line["maskw"]["b"]] = self.unhidden.get(line["maskw"]["b"], True)
        if op == "handover":
            known = {line["addresses"]: True}
        if op not in OPEN:
            outs = outs | {x for x in {*written(line)} & self.buffers.keys() if not x.startswith("const.")}
        reads = (x for x in spots(line) if x["b"] in self.buffers and x["b"] not in outs)
        plain = (op in OPEN or self.is_class) and op != "words" and not line.keys() & {"signs", "tenant"}
        plain = plain and all(self.is_public(x, line.get("dims", ())) for x in reads)
        if op == "planes":  # Only the first row has the signs.
            return self.unhidden.update({name: plain or name != line["out"][0] for name in outs})
        if op == "forward" and line["matrix"] in self.signed and self.is_public(line["high"]):
            plain = self.cancels.get(line["low"]["b"]) == (self.fixed_as[line["matrix"]], line["grain"])
            plain &= line["grain"] in self.periods
        for name in outs:
            self.cancels.pop(name, None)
        if op == "sum" and not plain and line["out"]["b"] not in self.unhidden:
            self.note_cancelling(line["out"], line["dims"], *(x for x in line["in"] if not self.is_public(x, line["dims"])))
        for name in outs:
            self.unhidden[name] = (
                plain
                and self.unhidden.get(name, True) is True
                and self.alike(line, {"b": name})
                and "words" not in self.buffers[name]
            )
        self.unhidden |= known

    def note_cancelling(self, out, dims, x={}, *more):
        """Public numbers times the signs of a period, each at its place, cancel those of their matrix."""
        if not more and x.get("b") in self.signed and (key := self.signs.get(x["b"])):
            run, n = self.indexed[key][2] // self.cards, self.cards * prod(dims)
            if (
                dims[-1:] == [run]
                and x == {"b": x["b"], "s": [run, 1][-len(dims) :]}
                and {"c": run} | out == {"b": out["b"], "c": run, "s": [self.cards * run, 1][-len(dims) :]}
                and ("c" in out or self.cards == 1)
                and self.buffers[out["b"]]["n"] == n
            ):
                self.cancels[out["b"]] = key, n

    of_class, is_class = None, False  # A class's lines are the verifier's, so only words are secret there.

    def alike(self, line, view):
        """In a class, what the verifier makes of words, and a model's own constants, are secret."""
        if not self.of_class:
            return True
        if view["b"] not in self.of_class.unhidden:
            return "v" not in line["who"] and line["op"] != "const"
        return self.of_class.is_public(view) and (line["op"] != "const" or line["data"] == self.of_class.data[view["b"]])

    def follow_class(self, lines):
        c = Values()
        c.cards, c.buffers, c.unhidden, c.cancels, c.signed, c.signs = self.cards, {}, {}, {}, set(), {}
        c.rounds = {x["r"]["b"]: x["summands"] for x in lines if x["op"] == "sumcheck" and "maskw" not in x}
        c.data = {x["out"]: x["data"] for x in lines if x["op"] == "const"}
        c.trail, c.longest, c.is_class = {}, {}, True
        for x in lines:
            if x["op"] == "buf":
                c.buffers[x["name"]] = x
            else:
                c.follow_trail(x, outs := c.outs(x))
                c.note_public(x, outs)
        self.of_class = c

    def follow_trail(self, line, outs):
        """No word may weigh what a bare sum-check leaves, or its operands would hold it."""

        def follows(views, dims):
            spans = ((x, self.span(x, dims) if len(dims) == len(x.get("s", "?")) else (0, inf)) for x in views)
            on = [x for x, (a, b) in spans if any(i is None or a <= i < b for i in self.trail.get(x["b"], ()))]
            hidden = [x for x in views if not self.is_public(x, dims)]
            need(not (on and hidden) or on == hidden == on[:1], "words weigh the terms of a bare sum-check")
            return bool(on)

        if line["op"] == "sumcheck":
            at = line["coef"].get("o", 0)
            for s in line["summands"]:
                public = [x for x in s["in"] if not x.get("secret")]
                n, on = len(s["in"]) - len(public), follows(public, [d["n"] for d in s["dims"]])
                if on or "maskw" not in line:
                    self.trail.setdefault(line["coef"]["b"], set()).update(range(at, at + n))
                at += n
        elif line["op"] in OPEN:
            reads = [x for x in spots(line) if x["b"] in self.buffers and x["b"] not in outs]
            if follows(reads, line.get("dims", ())):
                self.trail |= {name: {None} for name in outs if not name.startswith("phi.")}

    def keep_apart(self, line, outs):
        """What only the prover wrote isn't what the verifier reads."""
        if line.get("who", "p") == "p":
            return self.unshared.update(outs)
        op, line = line["op"], line | {"logs": 0}  # which only the prover reads
        read = (
            named(
                line
                | ({} if line.get("add") or isinstance(line.get("out"), dict) and "l" in line["out"] else {"out": 0})
            )
            if op in OPEN or op == "check"
            else named(
                [*factors(line) * (op == "sumcheck"), *(line[key] for key in ("lambda", "cardw") * (op == "lanes"))]
            )
        )
        need(not (found := self.unshared.intersection(read)), f"the verifier reads what only the prover wrote: {found}")
        if op == "send" and line["n"] == self.buffers[line["in"]["b"]]["n"]:
            self.unshared.discard(line["in"]["b"])

    # Arithmetic

    def on_buf(self, line):
        self.buffers[line["name"]] = line

    def on_const(self, line):
        if line["data"] == [0] * (n := len(line["data"]) // 2) + [1] * n and n > 1:
            self.steps[line["out"]] = n
        if line["data"] in ([*range(256)], [*range(128), *map(str, range(PRIME - 128, PRIME))]):
            self.counting.add(line["out"])
        if self.buffers[line["out"]]["kind"] == "list":
            self.longest[line["out"]], self.lists[line["out"]] = max(line["data"]), line["data"]
        elif all(int(x) == 2**i for i, x in enumerate(line["data"])):
            self.doublings.add(line["out"])

    def on_sum(self, line):
        out, dims = line["out"], line["dims"]
        inputs = [line["in"]] if line["op"] == "copy" else [x.get("view", x) for x in line["in"]]
        if not self.rounds and inputs and inputs[0]["b"] in self.random:  # masks on their way to the seals
            self.sealing[out["b"]] = inputs[0]["b"]
            return
        if not self.rounds and inputs and inputs[0]["b"] in self.sealing:
            self.sealing[out["b"]] = self.sealing[inputs[0]["b"]]
        if line["op"] == "copy" and out["b"] in self.random and out["b"] not in self.holder:  # and to a pool
            return self.pooled[inputs[0]["b"]].append((out["b"], self.picked(inputs[0], dims)))
        if inputs and inputs[0]["b"] in self.mask_bits:
            return self.make_masks(line, inputs[0])
        if inputs and inputs[0]["b"] in self.dense_sums:
            return self.follow_dense(line, self.dense_sums[inputs[0]["b"]])
        need(out["b"] not in self.random and out["b"] not in self.coins, "masks or coins are overwritten")
        if (
            line["who"] != "p"
            and (names := set().union(*(self.messages_in.get(x["b"], ()) for x in inputs)))
            and not out["b"].startswith("phi.")
        ):
            self.messages_in[out["b"]] |= names
        need(out["b"] not in self.committed and out["b"] not in self.under, "committed words are overwritten")
        if (self.roots or self.periods) and (out["b"].startswith("weights.") and "v" in line["who"] or out["b"].startswith("hidden.")):
            read = (m for x in inputs * bool(self.periods) for m in self.read(x, dims))
            signs = {m for m in read if m.kind == "open" and m.name.endswith("/signs")}
            self.terms[out["b"]].append(line | {"who": ""} | ({"signs": signs} if signs else {}))
        if tape := self.tape:
            need(out["b"] not in named([tape.line["outs"], tape.line["phi"]]), "a term comes after the hand-over")
            if inputs and inputs[0]["b"] == tape.line["cells"]:
                need(dims == [tape.cells], "some cells aren't committed")
                tape.sheet, tape.first = out["b"], out.get("o", 0)
            elif (
                tape.sheet
                and prod(dims) == tape.cells
                and self.span(out, dims) == (tape.first, tape.first + tape.cells)
            ):
                tape.terms += [set().union(*(self.read(x, dims) for x in inputs))] * bool(
                    self.apart(inputs, dims, True)
                )
        if inputs and out["b"].startswith("values.") and inputs[0]["b"] not in self.random:
            self.values[out["b"]].append(self.span(out, dims))
        if (
            self.rings
            and self.cards == 1
            and prod(dims) % 864 == 0
            and inputs[1:]
            and inputs[-1]["b"].startswith("powers.")
        ):
            self.on_cards.add(
                (inputs[0]["b"], inputs[0].get("o", 0))
            )  # It weighs all tensors of the polynomial, and is no rule on them.
        if line["op"] == "copy" and inputs[0]["b"] in self.toss_of:
            self.copied[out["b"]] = line
        if line["op"] == "sum" and inputs and self.follow_last(line):
            inputs = inputs[1:]
        if line["op"] == "sum" and inputs and "v" in line["who"]:
            self.follow_test(line)
        if line["op"] == "sum" and inputs and self.reads_open and out["b"].startswith(("weights.", "hidden.")):
            self.note_join(line)
        self.filled[out["b"]] += prod(n for n, s in zip(dims, out["s"]) if s)
        if len(inputs) == 2 and inputs[0]["b"] in self.unrolled and inputs[1]["b"] in self.levels:
            return self.end_chain(line, *inputs)
        if len(inputs) == 2 and inputs[0]["b"] in self.ring_of and inputs[1]["b"] in self.coins and "l" in inputs[1]:
            return self.join_parts(line, *inputs)
        if line["op"] == "copy" and inputs[0]["b"] in self.coins and inputs[0].get("c"):
            self.own_coins.add(out["b"])
        for x in inputs:  # In a running fold, row weights meet the rows' values long before the columns.
            if x["b"] in self.own_coins and out["b"].startswith("weights.") and self.grouped:
                self.valued[x["b"], x.get("o", 0)] |= self.read(out, dims)
        for part in self.slices(line):
            marks = set().union(*(self.read(*part(x)) for x in inputs + ([out["l"]] if "l" in out else [])))
            self.write(marks, *part(out))
            for tree in self.trees_in(marks):  # Its row weights are the first earlier coins that its columns meet.
                if getattr(tree, "columns", None) in marks and not tree.own_mix:
                    tree.own_mix = {m for m in marks if m.name in self.toss_of and m.time < tree.worked}
                if (
                    tree.keep
                    and out["b"].startswith("weights.")
                    and inputs[-1].get("o") == tree.shape[0]
                    and prod(dims) * self.cards >= 2 * tree.line["len"]
                ):
                    self.bodies[tree.line["stack"]].append((out, dims, inputs[-1]["s"], inputs[-1].get("c")))
        for x in inputs:
            if x["b"] in self.own_coins:
                # Row weights meet a commitment's columns and then its rows' values, on which its terms end.
                names = self.row_weights[x["b"], x.get("o", 0)]
                names.update(tree.keep for tree in self.trees_in(marks) if tree.keep)
                for name in names:
                    self.weigh(self.read(out, dims) | self.valued[x["b"], x.get("o", 0)], ("weights", name))
            if x["b"] in self.packs and x["b"].startswith("words."):
                self.packs[out["b"]] = self.packs[x["b"]]
            if (kept := self.spent.get(("sample", x["b"]))) and "v" in line["who"]:
                first, end = self.span(x, dims)
                on_pad = (first, end) == (self.skip(kept), kept["tails"])
                need(on_pad or first >= kept["tails"], "outside points weigh other columns than pad and entries")
                need(
                    not (on_pad and first)
                    or (line["op"] == "copy" if kept["op"] == "tie" else self.ends_tail(line, end - first)),
                    "a pad's weights miss the end of the folded tail",
                )
                need(not on_pad or kept["stack"] not in self.spent["tested on pads"], "a pad is weighed twice")
                self.spent["tested on pads"] += [kept["stack"]] * on_pad
            if "v" in line["who"] and line["op"] == "sum":
                self.follow_pad(line, x)
            if ("on tails", x["b"]) in self.spent and "v" in line["who"]:
                self.spent["tail term"] = line
            if out["b"].startswith(("tails.", "pad.")):
                need(self.random.get(x["b"]) == "weights", "a copy's pads aren't its own")
                [tails] = {tree.line["tails"] for tree in self.trees.values() if tree.keep} - {0}
                need(
                    not x.get("o")
                    or (dims[-1], x["s"], x["o"])
                    == (pad(tails), [tails, 1][-len(dims) :], tails - pad(tails))
                    and (out["b"].startswith("tails.") or out == x | {"b": out["b"]}),
                    "a pad isn't the end of its tail",
                )
                self.spent["pad", out["b"]] = x.get("o", 0)
                self.spent["tied pads"] += [x.get("o", 0)] * out["b"].startswith("tails.")
            if x["b"] in self.late:
                self.claims[out["b"]].append((*self.span(out, dims), self.late[x["b"]].planes))
                self.ticks[-1].z = out["b"]
            if x["b"].startswith(ADVICE):
                self.advised[out["b"]] = x["b"].split(".")[0]
            if line["op"] == "copy" and self.claims.get(x["b"]):
                self.readings[out["b"]] = x, dims
            if "l" in x and self.buffers[out["b"]]["kind"] == "planes":
                self.gathered([x["l"]["b"], x["b"]], out["b"])
        if (
            len(inputs) == 1
            and inputs[0]["b"] in self.random
            and all(s or d == 1 for s, d in zip(inputs[0]["s"], dims))
        ):
            self.holder.setdefault(inputs[0]["b"], out["b"])
            self.spent.setdefault(("held at", inputs[0]["b"]), (out, inputs[0], dims))
        if line["op"] == "copy" and "v" in line["who"] and out["b"].startswith("weights."):
            self.spent["moved", inputs[0]["b"]].append((out, inputs[0], dims))

    def on_index(self, line):
        self.on_sum(line)
        if len(line["in"]) == 1 and (x := self.offsets.get(line["in"][0]["view"]["b"])) and line["in"][0]["div"] == 1:
            self.follow_offsets(line, x, **line["in"][0])
        else:
            need(line["out"]["b"] not in self.offsets, "offsets are overwritten")

    def on_copy(self, line):
        self.follow_signs(line)
        if line["in"]["b"] in self.counts and line["in"]["b"].startswith("bits."):
            self.counts = self.counts - {line["in"]["b"]} | {line["out"]["b"]}
            self.bit_areas.append(
                (line["out"]["b"], (span := self.span(line["out"], line["dims"]))[0], span[1] - span[0])
            )
        self.on_sum(line)
        self.follow_subsets(line)

    def on_spread(self, line):
        self.on_eq(line)
        self.follow_subsets(line)

    def slices(self, line):
        """One line of the prover's may make a few folds, along its output's outermost dim. Each keeps its own marks."""
        dims, strides = line["dims"], line["out"]["s"]
        d = max(range(len(dims)), key=lambda i: strides[i] * (dims[i] > 1))

        def part(view, i):
            if view["b"] in self.coins:
                return view, dims
            return view | {"o": view.get("o", 0) + i * view["s"][d]}, [*dims[:d], 1, *dims[d + 1 :]]

        stacked = (
            line["op"] == "sum" and line["in"] and line["in"][0]["b"].startswith("bits.") and dims[d] <= 128
        )  # binary coins, side by side
        if (line["who"] != "p" or dims[d] > 8) and not stacked:
            return [lambda view: (view, dims)]
        return [partial(part, i=i) for i in range(dims[d])]

    def on_eq(self, line):
        spots = [line[key] for key in ("r", "bits", "w", "x", "pos", "in") if key in line]
        self.write(set().union(*(self.read(x, n=inf) for x in spots)), line["out"], n=line.get("len", line.get("n")))
        for t in (t for t in (self.printed.values() if "bits" in line else ()) if t.c1 and {"b": t.c} == line["bits"]):
            self.write({t.mark}, line["out"] | {"o": line["out"].get("o", 0) + t.c0}, n=t.J1 * t.J2)

        if line["op"] == "eq" and (name := line["r"]["b"]) in self.coins:  # These weights add up to 1.
            time, its_round = self.coins[name]
            for i in range(first := line["r"].get("o", 0), first + (line["n"] - 1).bit_length()):
                # Tensors cut a tile's number in their own ways.
                need(
                    self.spent.setdefault(("eq", name, i), first) == first or line["tag"] == "words",
                    "two points overlap",
                )
                its_round.joins.add((name, i))
            self.write({Mark("eq", name, time)}, line["out"], n=line["n"])

    on_bitweights = on_eq

    def on_powers(self, line):
        self.on_eq(line)
        if (self.roots or self.primes or self.rings) and line.get("x", {}).get(
            "b"
        ) in self.coins:  # a polynomial's point
            self.coins[line["x"]["b"]][1].error += line["len"] / PRIME
            self.spent["variable", line["out"]["b"]] = line["len"]
            need(
                self.spent.setdefault(("point", line["x"]["b"], self.span(line["x"])), line["len"]) == line["len"],
                "two variables share a coin",
            )
            need(
                line["x"] == self.tie_line.get("z")
                or (line["t"], line["add"]) == (1, False)
                and (
                    self.kinds_of.get(line["w"]["b"]) == [1]
                    or line["w"]["b"] in self.coins
                    and self.span(line["w"]) + (line["w"]["b"],) != self.span(line["x"]) + (line["x"]["b"],)
                ),
                "a point's powers may vanish",
            )
        if "v" not in line["who"] and ("own", line.get("x", {}).get("b")) in self.spent:
            return  # The prover makes a rest.
        if points := self.outside.get(line.get("x", {}).get("b")):
            need(
                line["t"] == points and not line["x"].get("o") and line["w"]["b"] in self.coins,
                "a fold is tested at too few outside points, or under one coin",
            )
            self.at_outside.add(line["x"]["b"])
            self.spent["lengths", line["x"]["b"]].append(line["len"] * (self.cards if line.get("woven") else 1))
        for tree in (trees := [*self.trees_in(self.read(line.get("pos") or line["x"], n=inf))]):
            need(
                line["len"] * (self.cards if line.get("woven") else 1) < tree.length + self.cards,
                "a fold is tested at a greater length than its rate allows",
            )
        kept = [
            x
            for x in (*(x.line for x in self.trees.values() if x.keep), self.tie_line)
            if x.get("z") == line.get("x", 0)
        ]
        for x in kept:  # The answers' weights, for a tail or for what lies past it
            need(
                line["len"] >= x["tails"]
                and line["add"] == (("powers", line["out"]["b"]) in self.spent)
                and self.spent.setdefault(("on points", x["stack"]), line["w"]) == line["w"],
                "a stack's outside points have weights of two kinds",
            )
            self.spent["sample", line["out"]["b"]] = x
            self.spent["tested past tails"] += [x["stack"]] * (
                line["len"]
                >= min(
                    tree.length
                    for tree in self.trees.values()
                    if tree.keep and (x == tree.line or x == self.tie_line and tree.line["stack"] != "index")
                )
            )
        own = [tree for tree in trees if not tree.keep] or [self.spent.get(("own", line.get("x", {}).get("b")))]
        if own[0]:
            self.own_powers(line, *own)
        if not kept and any(tree.keep and tree.shape[0] == line["len"] for tree in trees):
            self.spent["on tails", line["out"]["b"]] = True
        if trees or "share" in line and line["tag"].endswith("tie"):
            self.spent["powers", line["out"]["b"]] = [
                (
                    0,
                    tails := (line.get("share") is not True and line.get("share")) or self.tails_of(trees, line["len"]),
                    tails,
                ),
                (line["len"], inf, inf),
            ]  # Tails have their own.

    def tails_of(self, trees, n):
        return next((tree.shape[0] for tree in trees if tree.shape[0] < n), 0)

    def ends_tail(self, line, n):
        """Whether this term lies on the last n columns of the positions' term on a tail, under its coins, and on the last card if cards share it."""
        need(tail := self.spent["tail term"], "a folded tail meets no positions")
        last = [{"o": 1, "c": 1, "s": [0, 0], "b": [0] * self.cards + [1]}] * bool(tail["in"][-1].get("c"))
        return (
            line["out"] == tail["out"] | {"o": tail["out"].get("o", 0) + tail["dims"][-1] - n}
            and (line["in"][0], line["dims"], line["scale"], line["add"])
            == (tail["in"][0], [2, n], tail["scale"], True)
            and [x | {"b": self.kinds_of.get(x["b"])} for x in line["in"][1:-1]] == last
        )

    def skip(self, line):
        return max(line["tails"] - pad(line["tails"]), 0)

    def on_evaluate(self, line):
        self.spent["evaluated"].append(self.spent.get(("pad", line.get("tail", {}).get("b")), 0))

    def ignore(self, line):
        pass

    on_aside = on_join = on_deal = on_lay = on_formula = on_limbs = on_lanefolds = ignore
    on_divide = on_limbsums = on_restsums = ignore
    on_receipts = on_zero = on_clear = on_feed = ignore
