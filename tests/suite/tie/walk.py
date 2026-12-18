# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A pass through the program beside the schedule's messages.

ATOMS finds the entry of a stream behind each of the plan's masks. RANKS follows what depends on which masks, and SECRECY what depends on secrets at all.
"""

import sys
from collections import Counter, defaultdict
from math import prod

import numpy as np

import local
from flow import BIT, ENTRY, KEPT, LATE, Flow, atom, split
from local import MASKS, PUBLIC, SECRET, SIGNS, WORDS
from planned import F2, INDEX, Fp, Reader, coin, width
from rounds import binary_rows, by_round, form, mask_rows

ATOMS, RANKS, SECRECY = range(3)


def same(a, b, keys):
    return all(a[key] == b[key] for key in keys.split())


def sampled(rows, skip, tails):
    """Three columns of each kept row's pad are followed to their places."""
    return skip, tails - 1, skip + rows * 37 % (tails - skip)


class Walk:
    def __init__(self, state, mode):
        self.state, self.plan, self.fault, self.cards = state, state.plan, state.fault, state.cards
        self.atoms, self.ranks, self.secrecy = mode == ATOMS, mode == RANKS, mode == SECRECY
        self.buffers, self.flow = state.buffers, Flow(state.cards, state.buffers, mode != ATOMS)
        self.next, self.sent = 0, 0  # the plan's next message, and how much of it is sent
        self.toss = -1  # the last draw
        self.top = 0  # the level of all that was sent
        self.leaf, self.level, self.commit = {}, {}, {}  # by tree
        self.parked, self.opened, self.drawn, self.pads, self.made = {}, Counter(), {}, {}, defaultdict(list)

    def run(self):
        flow = self.flow
        for self.at, x in enumerate(self.state.lines):
            self.drawn.pop(next(self.state.names(x.get("out")), None), None)
            getattr(self, "on_" + x["op"], self.on_local)(x)
            for b in self.state.ends.get(self.at, ()):
                if "units" in self.buffers[b] and (self.holds(b) or b in flow.far_atom or self.ranks and flow.read(b)):
                    self.fault("masks reach a buffer of which a prover may hold a part only", x, b)
                flow.drop(b)
        if self.next < len(self.plan.events):
            self.fault("the plan has messages that the program lacks", None, self.plan.events[self.next])

    def holds(self, b):
        return self.atoms and b in self.flow.atom and self.flow.atom[b].any()

    def message(self, kind, x):
        if (event := self.plan.events[self.next : self.next + 1]) and event[0][0] == kind:
            return event[0]
        sys.exit(self.fault("the order of messages differs", x, kind, event) or 1)

    def take(self, kind, x):
        event = self.message(kind, x)
        self.next += 1
        return event

    def draw(self, work, x, strings=0):
        _, bits, self.toss = self.take("draw", x)
        if self.atoms and bits != work:
            self.fault("the bits of work differ", x, bits, work)
        self.strings(x, strings)
        return self.toss

    def strings(self, x, end):
        if self.atoms and end > sum(self.plan.counts[self.toss]):
            self.fault("the program reads more strings than the plan draws", x, end)

    def sends(self, n, x):
        """The runs (leaf, first entry, length) of the next n numbers of 16 bytes."""
        runs = []
        while n:
            _, i, volume = self.message("send", x)
            per = 16 // width(i)
            if self.sent % per or not (k := min(n, (volume - self.sent) // per)):
                sys.exit(self.fault("the width of a message differs", x, i) or 1)
            runs.append((i, self.sent // per, k))
            self.sent, n = self.sent + k * per, n - k
            if self.sent == volume:
                self.next, self.sent = self.next + 1, 0
        return runs

    def places(self, n, x):
        return [(i, first + j) for i, first, k in self.sends(n, x) for j in range(k)]

    def check(self, x, level, item, what):
        """What lies under a cover depends on no more than the plan says."""
        cover, slot, bound = item
        if self.ranks:
            if level > min(slot, bound):
                self.fault(f"{what}: the rest may depend on masks above the plan's bound", x, level, bound, slot, cover)
            self.top = max(self.top, slot + 1)
            self.state.counts["items"] += 1

    def ranked(self, level):
        return level if self.ranks else 0

    def alone(self, x, v, n):
        """The atoms of a run of masks, to which nothing was added."""
        atoms, rests = self.flow.named(v, n)
        if rests.any():
            self.fault("a mask isn't its stream's entry alone", x, v)
        return atoms

    def answers(self, leaf, n, x, skip):
        [(i, first, _)] = self.sends(n, x)
        if self.atoms and (self.plan.answers.get(i) != leaf or first or self.plan.skips.get(leaf, 0) != skip):
            self.fault("answers or their skip differ", x, i, skip)

    def oracle(self, x, rows, wide):
        _, leaf, *sizes = self.take("commit", x)
        if self.atoms and ([*sizes, width(leaf)] != [x["n"], rows, wide]):
            self.fault("the size of an oracle differs", x, sizes, rows)
        unsalted = self.state.batch and self.plan.cards[len(self.commit)] in (1, 2, 4, 8, 16)
        if self.atoms and (("salt" in x) == bool(unsalted) or x["tree"] in self.commit):
            self.fault("the salt differs, or the tree isn't new", x)
        self.leaf[x["tree"]], self.commit[x["tree"]] = leaf, x
        return leaf

    def query(self, x, tree, rows):
        _, _, leaf, points, *sizes = self.take("query", x)
        if self.atoms and (leaf, sizes) != (self.leaf[tree], [x["t"], x["n"], rows]):
            self.fault("an opening's sizes differ", x, leaf, sizes, rows)
        if self.atoms and self.plan.drawn[points][:2] != (self.toss, x["first"]):
            self.fault("an opening's points differ", x)

    def same_message(self, x, root, keys):
        first = self.commit[root["tree"]]
        shapes = ([(self.buffers[b]["kind"], self.buffers[b]["n"]) for b in y.get("pieces", ())] for y in (root, first))
        if self.atoms and not (same(root, first, keys) and next(shapes) == next(shapes)):
            self.fault("another message than the tree's is named", x)

    def on_local(self, x):
        local.step(self.state, self.flow, x, self.secrecy)

    def on_aside(self, x):
        pass

    on_join = on_bind = on_once = on_layout = on_batch = on_foldweigh = on_aside

    def on_coins(self, x):
        n, kind = self.buffers[x["out"]]["n"], self.buffers[x["out"]]["kind"]
        if x["op"] == "coinbits":
            n = -(-n // dict(bits=2, list=256).get(kind, 8))
        elif x["op"] == "bytes":
            n = 3 * -(-n // 128) if x.get("packed") else -(-n // 32)
        self.strings(x, x["first"] + n * self.flow.rows(x["out"]))
        self.flow.drop(x["out"])

    on_bytes = on_coinbits = on_coins

    def on_prime(self, x):
        self.strings(x, x["first"] + 209 * 16384)
        self.flow.drop(x["out"])

    def on_work(self, x):
        self.draw(x["bits"], x)

    def on_draw(self, x):
        self.flow.write(x["out"], PUBLIC, 2 * x["n"] if x["op"] == "exponents" else None)

    on_exponents = on_order = on_bitweigh = on_draw

    def on_zero(self, x):
        self.flow.drop(x["out"])
        self.flow.const.pop(x["out"], None)

    def on_const(self, x):
        self.on_zero(x)
        self.made[x["out"]] = [x]
        if len(x["data"]) <= 4096 and all(type(d) is int and 0 <= d < 2**62 for d in x["data"]):
            self.flow.const[x["out"]] = np.array([x["data"]], np.int64)

    def on_sum(self, x):
        flow, b, copy = self.flow, x["out"]["b"], x["op"] == "copy"
        ins = [x["in"]] if copy else x["in"]
        pure = x.get("scale", 1) == 1 and any(v["b"] in flow.atom for v in ins)
        if flow.levels or pure or b in flow.atom or b in flow.far_atom:
            flow.view_line(x, ins, x.get("add", False), pure)
            if "prime" in x and len(ins) == 2 and ins[0]["b"] in flow.atom and x["dims"][1:] == [352]:
                self.late(x)
        flow.const.pop(b, None)
        if self.atoms and copy and x["in"]["b"] in self.drawn and self.buffers[x["in"]["b"]]["kind"] == "field":
            self.kept_pads(x)
        if "prime" in x or b in self.made:
            self.made[b].append(x)

    on_copy = on_sum

    def on_index(self, x):
        ins = [v["view"] for v in x["in"]] if x["op"] == "index" else [x["base"], x["in"]]
        self.flow.view_line(x, ins, False, False)

    on_power = on_index

    def on_random(self, x):
        flow, state, b, key = self.flow, self.state, x["out"], x["key"]
        shape, kind = (flow.rows(b), self.buffers[b]["n"]), self.buffers[b]["kind"]
        flow.drop(b)
        if key == "proof":
            stream = state.serial.setdefault(self.at, len(state.serial) + 1)
            rank = state.rank.setdefault(stream, np.zeros(shape, np.int32))
            flow.atom[b], flow.rest[b] = atom(stream, *np.indices(shape, sparse=True)), np.zeros(shape, np.int32)
            if self.ranks:
                flow.level[b] = rank.copy(), 1
        else:
            self.drawn[b] = x
            if self.ranks and not state.batch and kind == "field":
                flow.level[b] = 1 if key.startswith("master") else 2
        if self.secrecy:
            flow.level[b] = SIGNS if key != "proof" and kind == "planes" else MASKS

    def late(self, x):
        """A late mask is the number with the 352 bits of eleven words of a stream, modulo the prime."""
        (bits, weights), n = x["in"], x["dims"][0]
        plain = bits == {"b": bits["b"], "s": [352, 1]} and weights == {"b": weights["b"], "s": [0, 1]}
        plain = plain and x["out"]["s"] == [1, 0] and x["scale"] == 1 and not x["add"]
        atoms = self.alone(x, bits, 352 * n).reshape(self.cards, n, 352)
        first = atoms[:, :, 0]
        whole = (atoms == first[:, :, None] + np.arange(352)).all() and (first & BIT).all()
        if not (plain and whole and not ((first & ENTRY) % 352).any() and self.powers_of_two(weights["b"], x["prime"])):
            return self.fault("late masks aren't numbers of 352 bits of a stream", x)
        atoms, rests = (a[:, x["out"].get("o", 0) :][:, :n] for a in self.flow.own(x["out"]["b"]))
        atoms[:], rests[:] = LATE + (first - BIT & ~ENTRY) + (first & ENTRY) // 352, 0

    def powers_of_two(self, b, prime):
        """Whether entry j is 2^j. Entry 2048 + j of the prime's buffer is, also for j below 0, so both sides are taken times 2^4096."""

        def power(j):
            [y] = [y for y in self.made[powers["b"]] if 0 <= j - y["out"].get("o", 0) < y["dims"][0]]
            assert y["out"]["s"] == [1] and not y["add"] and y["prime"] == prime
            assert all(v["b"] == prime and v.keys() <= {"b", "o", "s"} for v in y["in"])
            i = j - y["out"].get("o", 0)
            return y["scale"] << 4096 + sum(v.get("o", 0) + v["s"][0] * i - 2048 for v in y["in"])

        try:
            [x] = self.made[b]
            factors, powers = x["in"]
            [a], [exponents] = self.made[factors["b"]], self.made[powers["l"]["b"]]
            assert x["prime"] == prime and x["scale"] == powers["ls"] == 1 and not (x["add"] or powers.get("o"))
            assert all(v["s"] == [1] and not v.get("o") for v in (factors, powers["l"], x["out"]))
            return all(int(a["data"][j]) * power(exponents["data"][j]) == 1 << 4096 + j for j in range(352))
        except (KeyError, TypeError, ValueError, AssertionError):
            return False

    def on_values(self, x):
        if x["planes"]["b"] in self.flow.atom and (x["coefs"], x["width"], x["slots"], x["c0"]) == ([1], 1, x["R"], 0):
            return self.flow.spell(x["planes"], x["places"] * x["R"], x["out"], 32)
        self.on_local(x)

    def on_unpack(self, x):
        if x["in"]["b"] in self.flow.atom and not self.flow.long(x["out"]["b"]):
            return self.flow.spell(x["in"], x["n"], x["out"], 128)
        self.on_local(x)

    def on_call(self, x):
        flow, name, outs = self.flow, x["name"], [x["bufs"][role] for role in x.get("writes", ())]
        if name == "park":
            self.parked[x["args"]["key"]] = flow.read(x["bufs"]["in"])
        elif name == "unpark":
            flow.write(outs[0], self.parked[x["args"]["key"]])
        elif name == "fetch":
            public = "addresses" in x["args"]["file"] or x["args"]["file"].startswith("tape")
            flow.write(outs[0], SECRET * (self.secrecy and not public))
        elif name != "await":
            named = {*self.state.names(x)}
            level = max([SECRET * self.secrecy, *map(flow.read, named - {*outs})])
            if any(map(self.holds, named)) or self.ranks and level:
                self.fault("a call touches masks", x, name)
            for b in outs + [c["codes"] for c in x.get("coded", {}).values()]:
                flow.write(b, level, add=True)

    def on_handover(self, x):
        for key in "x", "cells":
            self.flow.write(x[key], max(self.ranked(self.top), self.flow.read(x["words"]) if "words" in x else 0))

    def on_receipts(self, x):
        if self.ranks and self.flow.read(x["in"], 3 * x["count"]):
            self.fault("a score depends on a mask", x)

    def on_send(self, x):
        state, plan, n, done = self.state, self.plan, x["n"], 0
        (atoms, rests), level = (y.ravel() for y in self.flow.named(x["in"], n)), self.flow.read(x["in"], n)
        for i, first, k in self.sends(n * self.flow.rows(x["in"]["b"]), x):
            kind, run = plan.item.get(i, [[None]])[0][0], slice(done, done := done + k)
            if kind == "value":
                lead, *rest = Reader(plan.own[i], 1).terms("VV")
                mask = plan.term(1, lead)[2][0][1][0]
                slot = plan.random[mask][1]
                for j, a in enumerate(atoms[run] if self.atoms else (), first):
                    state.covers(a, mask, j, slot, x)
                self.check(x, int(rests[run].max()), (mask, slot, plan.bound("F", 1, rest)), "values")
            elif kind == "entry":
                if self.atoms:
                    places, rows = [(i, first + j) for j in range(k)], [{j: 1} for j in range(k)]
                    state.matched[self.at, i] = state.match(x, places, rows, atoms[run])
                for rest, item in zip(rests[run], state.matched[self.at, i]):
                    self.check(x, int(rest), item, "entries")
            elif not (kind == "told" or i in plan.checked or i in plan.bare):
                self.fault("a message is neither item, answer nor solved", x, i)
            elif self.ranks:
                self.top = max(self.top, level)
            elif level and (kind or i not in plan.checked):
                self.fault("a message without a mask reads secrets", x, level)
        if self.secrecy:
            self.flow.write(x["in"], PUBLIC, n)

    def on_tie(self, x):
        plan, [(i, _, _)] = self.plan, self.sends(2 * self.cards * x["total"], x)
        sizes = x.get("skip", 0), self.cards * x["total"], x["tails"]
        if self.atoms and (plan.answers.get(i) != 6 or sizes != (plan.skip, plan.kept_rows, plan.tails)):
            self.fault("a tie's sizes differ", x)
        if self.ranks and self.flow.read(x["in"]) > 2:
            self.fault("tied answers depend on the proof's masks", x)
        self.top = max(self.top, 2)
        if self.secrecy:
            self.flow.drop(x["in"]["b"])

    def on_given(self, x):
        batch, index = self.state.batch, x["stack"] == "index"
        self.leaf[x["tree"]] = INDEX if index else 8 if batch and x["stack"] == "safeguard" else 1
        self.level[x["tree"]] = level = self.ranked(0 if batch or index else 1)
        self.flow.write(x["answers"], level, 2 * x["rows"])
        self.flow.write(x["z"], PUBLIC, 2)

    def kept_pads(self, x):
        stream, skip = self.drawn[x["in"]["b"]], self.plan.skip
        self.pads[x["out"]["b"]] = x, (oracle := self.state.by_label[stream["key"], int(stream["label"])])
        row, column = np.divmod(self.flow.index(x["in"], x["dims"]), oracle["tails"])
        row = self.cards * (oracle["start"] + row) + np.arange(self.cards)[:, None]
        if (column < skip).any() or not stream["key"].startswith("weights"):
            self.fault("a copy takes more of a kept tail than its pad", x)
        a, b, c = (column == y for y in sampled(row, skip, oracle["tails"]))
        self.flow.note_far(x, np.where(a | b | c, KEPT + (row << 20) + column, 0))

    def on_evaluate(self, x):
        if self.atoms and "tail" in x:
            (copy, oracle), index = self.pads[b := x["tail"]["b"]], self.flow.index
            before = [y["op"] for y in self.state.lines[max(self.at - 8, 0) : self.at] if b in self.state.names(y)]
            if not (
                before == ["zero", "copy"]
                and (index(copy["in"], copy["dims"]) == index(copy["out"], copy["dims"])).all()
                and prod(copy["dims"]) == oracle["rows"] * (oracle["tails"] - self.plan.skip)
                and x["answers"].get("o", 0) == 2 * oracle["start"]
                and x["tail"].keys() == {"b"}
            ):
                self.fault("a tie's answers don't take the copy's whole pad alone", x)
        self.on_local(x)

    def kept_tail(self, x):
        """A first table's setup runs in the folder master."""
        stream, keep = self.drawn.get(x["tail"]["b"]), x["keep"]
        oracle = stream and self.state.kept.get(
            (stream["key"].replace("master", "weights"), keep.removeprefix("master/"))
        )
        if not (
            oracle
            and oracle["label"] == int(stream["label"])
            and stream["key"].startswith("master") == keep.startswith("master/")
            and x["tail"].keys() == {"b"}
            and same(x, oracle, "rows tails")
            and (x["op"] != "open" or same(x, oracle, "start total") and int(x["salt"]) == oracle["salt"])
        ):
            self.fault("a kept tail isn't the setup's", x, oracle)

    def on_early(self, x):
        self.atoms and "tail" in x and self.kept_tail(x)
        self.on_local(x)

    def on_commit(self, x):
        plan, flow, cards, tails, points = self.plan, self.flow, self.cards, x["tails"], x.get("points", 2)
        rows = [p | {"o": p.get("o", 0) + r * p["stride"]} for p in x["parts"] for r in range(p["rows"])]
        ways = cards if x.get("woven") else 1
        # Entry e of card k's row j, with the tail ahead, lies at this column and row.
        place = (lambda k, j, e: (cards * e + k, j)) if x.get("woven") else lambda k, j, e: (e, cards * j + k)
        leaf, n, low, level = self.oracle(x, len(rows) * cards // ways, 16), len(rows) * tails, 0, 0
        tail = np.broadcast_to(self.alone(x, x["tail"], n), (cards, n)).reshape(cards, len(rows), tails)
        length, blocks = plan.blocks(leaf)
        if self.atoms and length != max(ways * (tails + max(p["len"] for p in rows)), ways * tails + 1):
            self.fault("the length of rows differs", x, length)
        for count, ahead, mask, load in blocks:
            mine = range(low * ways // cards, (low + count) * ways // cards)
            loaded = max((flow.read(rows[j], rows[j]["len"]) for j in mine), default=0)
            if ahead:
                item = "rows", leaf, low, count, ahead
                if item not in plan.item[leaf] or ahead != ways * tails or plan.random[mask][0] != "random":
                    self.fault("these rows are no item", x, item)
                slot = plan.random[mask][1]
                for j in mine if self.atoms else ():
                    for k, e in np.ndindex(cards, tails):
                        column, row = place(k, j, e)
                        self.state.covers(tail[k, j, e], mask, column * count + row - low, slot, x)
                self.check(x, loaded, (mask, slot, plan.depends(load)), "rows")
            level = max(level, loaded, self.ranked(slot + 1) if ahead else flow.read(x["tail"], n))
            low += count
        if self.atoms:
            laid = self.state.laid[leaf] = {}
            for j, p in enumerate(rows):
                if p["b"] in flow.atom:
                    atoms = np.broadcast_to(flow.named(p, p["len"])[0], (cards, p["len"]))
                    k, e = atoms.nonzero()
                    at = (y.tolist() for y in np.broadcast_arrays(*place(k, j, tails + e)))
                    laid.update(zip(zip(*at), atoms[k, e].tolist()))
                for (k, e), a in flow.far_atom.get(p["b"], {}).items():
                    if 0 <= e - p["o"] < p["len"]:
                        laid[place(k, j, tails + e - p["o"])] = a
            if blocks[1:] and not blocks[1][1]:  # uniform rows, whose tails are part of them
                laid |= {(e, cards * j + k): int(tail[k, j, e]) for j in (1, 2) for k, e in np.ndindex(cards, tails)}
        self.level[x["tree"]] = level
        self.draw(0, x, points)
        self.answers(leaf, points * len(rows) * cards // ways, x, ways * x.get("skip", 0))
        flow.write(x["answers"], self.ranked(level), points * len(rows))
        flow.write(x["z"], PUBLIC, points)
        self.top = max(self.top, self.ranked(level))

    def on_open(self, x):
        self.strings(x, x["first"] + x["t"])
        self.flow.drop(x["pos"])
        if "keep" not in x:
            first = self.commit[x["tree"]]
            shapes = ([p | {"b": 0} for p in y["parts"]] for y in (first | x, first))
            other = any(x.get(key, first.get(key)) != first.get(key) for key in ("tail", "tails", "n", "woven", "salt"))
            if self.atoms and (other or next(shapes) != next(shapes)):
                self.fault("an opening names other rows, tail or salt than its commit", x)
            return self.query(x, x["tree"], x["rows"] * (1 if x.get("woven") else self.cards))
        self.opened[x["stack"]] += x["rows"]
        if self.ranks and "tail" in x and self.flow.read(x["tail"]) != self.level[x["tree"]]:
            self.fault("a kept tail has another slot", x)
        self.atoms and "tail" in x and self.kept_tail(x)
        if not x.get("more"):
            if self.opened.pop(x["stack"]) != x["total"]:
                self.fault("a stack isn't opened whole", x)
            self.query(x, x["tree"], self.cards * x["total"])

    def on_sumcheck(self, x):
        state, flow, masked, along = self.state, self.flow, "masks" in x, x.get("along", 0)
        shape, summands = form(x, self.buffers, self.cards)
        k, ends = shape[0], sum(len(secret) for _, secret in summands)
        places, slopes, tosses = [], [], []
        if masked:
            places += self.places(1, x)
            self.draw(x["work"], x, 1)
        for n in by_round(*shape):
            places += self.places(n, x)
            slopes += self.places(along, x)
            tosses.append(self.draw(x["work"], x, 1))
        places += self.places(ends, x)
        ends and self.draw(x["work"], x, ends)
        pads = along and self.alone(x, x["pads"], len(slopes))[0]
        if self.atoms and masked:
            F = F2 if self.buffers[x["masks"]["b"]]["kind"] == "g127" else Fp
            r = [coin(F, toss, 0) for toss in tosses]
            rows, sigmas = mask_rows(F, *shape, r)
            rows += ({sigmas + u: F.add(F.mul(r[-1], r[-1]), F.mul(F.of(-1), r[-1]))} for u in range(ends))
            state.matched[self.at] = state.match(x, places, rows, flow.named(x["masks"], sigmas + ends)[0][0]), sigmas
            state.matched[self.at, "slopes"] = state.match(x, slopes, [{j: 1} for j in range(len(slopes))], pads)
        elif self.atoms and any(i not in self.plan.bare for i, _ in places):
            self.fault("a bare message isn't bare in the view", x)
        public = 0
        if flow.levels:
            rounds, values, public = self.lanes(x, k) if x["op"] == "lanes" else self.summed(x, k, summands)
            if masked:
                items, sigmas = state.matched[self.at]
                xis = self.alone(x, x["masks"], sigmas + ends)[0][sigmas:]
                rounds[-1] = max([rounds[-1], *map(state.rank_of, xis)])
                levels = [0, *(level for level, n in zip(rounds, by_round(*shape)) for _ in range(n)), *values]
                for level, item in zip(levels, items, strict=True):
                    self.check(x, level, item, "sum-checks")
            elif max(rounds) > SIGNS * self.secrecy:
                self.fault("a bare sum-check reads masks, or other secrets than signs", x, max(rounds))
            if self.secrecy and public == WORDS:
                state.notes["sum-checks have public operands that read the member's words"] += 1
            elif self.secrecy and public:
                self.fault("a public operand reads secrets", x, public)
        flow.write(x["r"], PUBLIC, k)
        flow.write(x["coef"], public)
        masked and flow.write(x["maskw"], PUBLIC, 1, True)

    on_lanes = on_sumcheck

    def summed(self, x, k, summands):
        """The levels of the rounds, of the values that are sent, and of the public operands."""
        rounds, values, public = [0] * k, [], 0
        for summand, (own, secret) in zip(x["summands"], summands):
            dims = [d["n"] for d in summand["dims"]]
            levels = [int(np.max(self.flow.read_view(v, dims, [False] * len(dims)))) for v in summand["in"]]
            public = max([public, *(level for level, v in zip(levels, summand["in"]) if not v.get("secret"))])
            values += (level for level, v in zip(levels, summand["in"]) if secret and v.get("secret"))
            for a in own if max(levels) else ():
                rounds[a] = max(rounds[a], *levels)
        return rounds, values, public

    def lanes(self, x, k):
        flow, along = self.flow, x.get("along")
        apart = {x[key]["b"] for key in "masks maskw phi r coef out pads told values at".split() if key in x}
        level = max(map(flow.read, {*self.state.names(x)} - apart))
        if along:
            slope = max(flow.read(x["values"], along << k), flow.read(x["at"], along * k))
            items = self.state.matched[self.at, "slopes"]
            for item in items:
                self.check(x, slope, item, "slopes")
            flow.write(x["told"], self.ranked(max(slope, *(slot + 1 for _, slot, _ in items))), along * k)
        flow.write(x["out"], level)
        return [level] * k, [], 0

    def on_bitcommit(self, x):
        plan, leaf = self.plan, self.oracle(x, 64, 8)
        length, [(_, tails, mask, load)] = plan.blocks(leaf)
        sizes = tails, length, plan.random_shape(mask), plan.more.get(leaf, 0)
        wanted = self.cards * x["tails"], self.cards * x["len"], [tails - 1, 63], x["points"] - 1
        if self.atoms and (sizes != wanted or ("rows", leaf, 0, 64, tails - 2) not in plan.item[leaf]):
            self.fault("a binary root's sizes differ", x, sizes)
        self.state.whole[mask] += 64 * tails * self.atoms
        self.binary(x, max(map(self.flow.read, x["pieces"])), mask, load, x["points"])
        self.answers(leaf, 64 * x["points"], x, 0)

    def on_foldcommit(self, x):
        plan, leaf = self.plan, self.oracle(x, 16, 8)
        length, [(_, tails, mask, load)] = plan.blocks(leaf)
        tail = self.alone(x, x["tail"], 768 // self.cards).ravel()
        if self.atoms:
            if (tails, length) != (384, 384 + 2 * self.cards * x["count"]) or (
                "rows",
                leaf,
                1,
                16,
                24,
            ) not in plan.item[leaf]:
                self.fault("a folded tree's sizes differ", x, tails, length)
            stream, *at = split(tail)
            rank = self.state.rank.get(int(stream[0]))
            if (tail >> 40 != max(stream[0], 1)).any() or len(np.unique(tail)) < 768 or rank[*at].any():
                self.fault("a folded tree's tail isn't fresh words of a stream", x)
            else:
                rank[*at] = plan.random[mask][1] + 1
                self.state.whole[mask] += 768
        self.binary(x, self.flow.read(x["in"], x["count"]), mask, load, 7)
        self.answers(leaf, 7, x, 22)

    def binary(self, x, loaded, mask, load, points):
        slot = self.plan.random[mask][1]
        self.check(x, loaded, (mask, slot, self.plan.depends(load)), "binary rows")
        self.level[x["tree"]] = max(loaded, self.ranked(slot + 1))
        self.draw(0, x, points)

    def on_bitfold(self, x):
        flow, k, places, level = self.flow, x.get("blocks", 2), self.places(1, x), 0
        self.draw(x["work"], x, 1)
        for _ in range(k):
            places += self.places(26, x)
            self.draw(x["work"], x, 3)
        masks = self.alone(x, x["masks"], 27 * k)[0]
        if self.atoms:
            self.state.matched[self.at] = self.state.match(x, places, binary_rows(k), masks)
        for root in x.get("roots", ()):
            self.same_message(x, root, "len tails label cuts islands")
            weights = max(map(flow.read, self.state.names(root["terms"])), default=0)
            out = max(self.level[root["tree"]], *map(flow.read, root["pieces"]))
            flow.write(root["out"], out)
            flow.write(root["weights"], weights)
            level = max(level, out, weights)
        if x["op"] == "bitend":
            level = max(flow.read(x["out"]), flow.read(x["weights"]))
            flow.write(x["weights"], flow.read(x["weights"]))
        for n, item in enumerate(self.state.matched[self.at]):
            self.check(x, level if n else 0, item, "sum-checks in E")
        flow.write(x["maskw"], PUBLIC, 1, True)

    on_bitend = on_bitfold

    def on_bitopen(self, x):
        self.same_message(x, x, "len tails label cuts islands n")
        self.query(x, x["tree"], 64)
        self.draw(x["work"], x, x["t"] + self.commit[x["tree"]]["points"])

    def on_foldopen(self, x):
        for tree in x["trees"]:
            self.same_message(x, tree, "tail in count")
            self.query(x, tree["tree"], 16)
