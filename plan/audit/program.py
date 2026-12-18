# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Reads a program line by line, then checks the whole: every table is tested, every rule joins, and the errors add up. See spec/PROTOCOL.md, section 11."""

import json
import re
from bisect import bisect
from collections import Counter, defaultdict, deque
from functools import cache
from math import inf
from pathlib import Path

import numpy as np

from plan.audit.binary import Binary
from plan.audit.commitments import Commitments
from plan.audit.common import COINS, LONG, PRIME, heard, kept, keyed_once, named, need, sides, written
from plan.audit.exact import Exact
from plan.audit.messages import Messages
from plan.audit.riders import Riders
from plan.audit.samples import Samples
from plan.audit.streams import Secrets
from plan.audit.sumchecks import Sumchecks
from plan.audit.tape import Tape
from plan.audit.ticks import Ticks
from plan.audit.values import Values


class Audit(Values, Messages, Commitments, Binary, Exact, Sumchecks, Tape, Ticks, Samples, Riders):
    region_of, named, pieces, blank, add_pieces = {}, {}, {}, set, set  # see PagedAudit

    def __init__(self, path):
        self.buffers, self.longest = {}, {}  # declarations; a list's largest entry, where known
        self.marks = defaultdict(dict)  # buffer -> {(start, end): marks}
        self.reach = defaultdict(set)  # mark -> the (kind, name) that it weighs
        self.coins, self.random, self.spent = {}, {}, defaultdict(list)
        self.holder = {}  # masks -> their sheet
        self.grouped, self.valued = [], defaultdict(
            set
        )  # the row lengths of commitments in a running fold; row weights -> the marks of the values they met
        self.row_weights = defaultdict(set)  # coins -> the weights whose rows they fold
        self.packs, self.committed, self.trees = {}, {}, {}  # words or their folds -> table; buffer -> its root's line
        self.hashed = {}  # table -> its root's line
        self.subsets, self.readings, self.subsets_at = (
            {},
            {},
            {},
        )  # Z or a copy -> Z and its matrices' round; a copy of row values -> their view
        self.claims = defaultdict(list)  # sheet -> (start, end, table) of its row values
        self.ticks, self.bare = [], {}
        self.advised, self.counts = (
            {},
            set(),
        )  # folds of the advice or of a copy's tails; the counts of sets and the sheet of their bits
        self.two_folds, self.outside, self.at_outside = [], {}, set()
        self.toss_of, self.kinds, self.one_fold = {}, defaultdict(list), json.loads(next(open(path))).get("folds") == 1
        self.once, self.tie, self.tied = (
            False,
            None,
            set(),
        )  # the mark of a copy's answers, and those that it meets in the equation
        self.bodies, self.sheet_of = (
            defaultdict(list),
            {},
        )  # a stack -> the weights on its folded entries; weights -> their sheet
        self.own_coins = set()  # coins that differ by card, or their copies
        self.distance = 0  # of hiding, from late masks and composite primes
        self.requests = 0  # how many were fixed at the start
        self.sealing, self.pooled = {}, defaultdict(
            list
        )  # totals -> the masks that they add up; those -> the pools that take them
        self.told, self.on_told = 0, set()  # the number of a model's words, and the coins that weigh them all
        self.rounds, self.subsets_of, self.sizes, self.room = [], {}, {}, {}
        self.open, self.closed = set(), set()  # buffers that only coins and constants decide, and those that they can't
        self.tossed, self.unrolled, self.tests, self.bounded = (
            {},
            {},
            {},
            [],
        )  # bytes -> their round; bits -> bytes; Z -> its words and error; words with bits
        self.fixed_as, self.indexed, self.signs = (
            {},
            {},
            {},
        )  # a matrix -> its sizes and side; these -> their planes' form; planes -> their matrix
        self.summed = inf  # the time of the last sum-check
        self.periods, self.standing = set(), {}  # of the signs; the errors of fixed matrices
        self.cleared, self.on_signs = Counter(), set()  # buffer -> its lines "zero"; what sum-checks leave on the signs
        self.unhidden = {}  # buffer -> whether it hides nothing, or the entries that don't
        self.cancels = {}  # public numbers times signs -> their matrix
        self.signed, self.keyless = set(), set()  # matrices and planes with the signs; rows of public bytes
        self.second, self.second_rows = set(), set()  # streams of the second stack's keys; its commitments
        self.public, self.index_tensors, self.placed = (
            {},
            {"index/matrices": [], "index/tape": [], "index/steps": []},
            {},
        )  # the index's commitments; its newest tensors; their copies
        self.folded, self.filled = (
            Counter(),
            Counter(),
        )  # a stack -> the length of its running fold; the entries written to a buffer
        self.offsets, self.lists, self.range = (
            {},
            {},
            {},
        )  # lists made of a draw's bytes, and constant ones; the bytes' range
        self.filed, self.counting = {}, set()  # files of bytes, with their coins; buffers that hold the bytes' numbers
        self.listed, self.steps_file, self.last_sums = [], [], deque(maxlen=3)  # files that are weighed, or lie in the index
        self.as_turns = {}  # of sum-checks, by their place in what is heard
        self.tape, self.heard, self.values = (
            None,
            [],
            defaultdict(list),
        )  # the last: where a sheet holds values of rows or folds
        self.makers = defaultdict(list)  # the lines that wrote an open buffer, since the last tick's end
        self.made_at, self.left_by = {}, {}  # the time of each; that of the sum-check which left a point or coefficients
        self.known = {}  # numbers of this tick's buffers, by their last line
        self.numbered, self.weighed_by, self.shares, self.watched = {}, {}, {}, {}  # see samples.py
        self.touched, self.under_masks = defaultdict(list), defaultdict(list)
        self.laid_open, self.from_masks, self.sheets, self.summed_up = set(), set(), set(), set()
        self.tainted, self.labels, self.named_labels, self.folded_words, self.halves = {}, {}, [], {}, {}  # see riders.py
        self.lasting, self.unopened, self.settled, self.retired = set(), set(), set(), set()
        self.salt = np.random.default_rng().integers(2**32)
        self.unshared = set()  # buffers that lines of the prover's alone have written
        self.twin_of = {}  # the verifier's weights on a tick's u, until it takes them at a point
        self.on_masks = {}  # masks -> their weights
        self.own_sums = defaultdict(list)  # the verifier's own sums among them, of all ticks
        self.copied, self.shown_by, self.folds_of, self.stacked, self.tie_line = (
            {},
            {},
            {},
            defaultdict(list),
            {},
        )  # see follow_test
        self.joins, self.steps = defaultdict(list), {}  # see note_join; constants of n zeros and n ones
        self.on_cards, self.dense_joins = set(), defaultdict(list)
        self.zeros, self.checks, self.inputs, self.batch, self.bit_areas, self.squares_on = (
            set(),
            defaultdict(list),
            [],
            {},
            [],
            defaultdict(list),
        )
        self.member = Path(f"{path}.class").exists()
        self.used, self.message, self.on_grams, self.ruled, self.unlaid, self.tested_in, self.unjoined = (
            {},
            0,
            set(),
            {},
            {},
            {},
            set(),
        )
        self.writes = defaultdict(list)  # what the verifier has written of a buffer since it was cleared
        self.messages_in = defaultdict(set)  # those that the verifier's sums bring into a buffer
        self.points = defaultdict(Counter)  # at which entries meet their sets
        self.laid = {}  # Z -> its first word in a sheet
        self.parts, self.ring_of = {}, {}  # a run -> its Z; weights on runs -> their bytes
        self.levels, self.rings = {}, defaultdict(list)  # L2 -> its gram, L3 -> its tick; b3 -> the tensors' runs
        self.joined = defaultdict(set)  # some messages -> the marks that they meet in the equation
        self.roots, self.under, self.binary_phi = (
            {},
            {},
            {},
        )  # binary roots; a piece -> its root and column; phi -> its last change
        self.dense, self.spelled = (
            {},
            {},
        )  # open weights of the binary equation -> what they weigh; that -> the sheet of its bits
        self.printed, self.late = {}, {}  # the fingerprints' tables, by c and by L
        self.prints, self.plain_terms = [], defaultdict(
            list
        )  # the fingerprints; a table -> the marks of each term on its plain words
        self.first_name = {}  # of committed rows that the prover makes again
        self.restored = set()  # the numbers of tables that the prover makes again
        self.codes = {}  # a coded table's committed rows -> the table, and how they are made
        self.end, self.at_end = (
            None,
            set(),
        )  # the mark of the binary phi's bits, and those that it meets in the equation
        self.squared = set()  # sheets with terms on their squares
        self.terms, self.doublings = (
            defaultdict(list),
            set(),
        )  # weights, and then (sheet, power) -> the lines that write them; lists 1, 2, 4, ...
        self.primes, self.ranged = {}, defaultdict(
            list
        )  # by buffer; sheet -> (start, end, the sheet of those words' bits)
        self.widths = {}  # (sheet, first word) -> the sheet of those words' bits, and their number
        self.residue_bits = {}  # their marks, by buffer
        self.Z_words = defaultdict(list)  # sheet -> (a tick, the first of its Z's words there, their count)
        self.late_sheets = set()  # those pairs of sheets on which closing identities rest
        self.mask_bits, self.dense_sums = (
            {},
            {},
        )  # what is made of a table of masks -> that table; of dense claims' L -> the tables by first row
        self.virtual = {}  # what is made of a near matrix -> its summands
        with open(path) as file:
            self.header = json.loads(next(file), object_pairs_hook=keyed_once)
            self.cards = self.header["cards"]
            need(self.header["format"] == 4, "another format")
            self.long = LONG.exists() and any(key in self.header["config"] for key in ("spread", "chain"))
            self.secrets, begun = Secrets(self.cards, self.buffers), set()
            if Path(f"{path}.class").exists():
                self.follow_class([*map(json.loads, open(f"{path}.class"))][1:])
            for self.time, text in enumerate(file, 2):
                given = text
                if self.restored:  # Such a table has a new buffer for each time that it is read.
                    text = re.sub(
                        r'\.(\d+)_\d+"', lambda found: f'.{found[1]}"' if found[1] in self.restored else found[0], text
                    )
                line = self.line = json.loads(text, object_pairs_hook=keyed_once)
                try:
                    need(line.get("who") in sides(line["op"]), "the line is another side's")
                    need(text != given or line.get("name") not in self.buffers or line["op"] != "buf", "a buffer is declared twice")
                    need(line["op"] != "const" or not any(self.marks.get(line["out"], {}).values()), "a term is overwritten")
                    if "phi." in text and line["op"] != "buf":
                        need(line.get("add") or named(line.get("out"))[0] not in begun, "the running claim is overwritten")
                        begun.update(re.findall(r'"([^"]*phi\.[^"]*)"', text))
                    need(text == given or self.remade(given), "only the prover's tables are made again")
                    need(line["op"] != "input" or line["values"]["b"] in self.marks, "some clients are told nothing")
                    need("private" not in line, "private.json may change this line")
                    self.guard(line)
                    self.watch_messages(line)
                    self.take_strings(line)
                    self.check_unchanged(line)
                    self.note_open(line)
                    self.heard += heard(line, self.spent.setdefault("trees", {}))
                    if "p" in line.get("who", ""):
                        self.secrets.follow(line)
                    need(
                        not {x.get("b") for x in line.get("parts", ()) if isinstance(x, dict)} & self.signed,
                        "the index shows the signs",
                    )
                    if line["op"] != "copy" and self.keyless:
                        self.keyless -= {*(written(line) if line["op"] == "call" else named(line.get("out")))}
                    if line["op"] == "zero":
                        need(
                            "v" not in line["who"] or not any(self.marks.get(named(line["out"])[0], {}).values()),
                            "weights are cleared behind their terms",
                        )
                        self.cleared[named(line["out"])[0]] += 1
                    if line["op"] == "zero" or line["op"] == "hot" and line["in"]["b"].startswith("addresses."):
                        self.keyless.add(name := named(line["out"])[0])
                        if line["op"] == "hot":
                            before = self.hot if self.index_tensors["index/tape"] == [name] else []
                            self.index_tensors["index/tape"], self.hot = [name], [*before, line["bits"]]
                            self.placed[name] = name, 0, line["n"]
                    self.follow_steps(line)
                    getattr(self, "on_" + line["op"])(line)
                    self.follow_samples(line)
                    self.follow_riders(line)
                    if line.get("who") == "c":
                        self.checks["clients"][-1].append(line)
                except AssertionError as error:
                    raise AssertionError(f"line {self.time} ({line['op']}, {line.get('tag')}): {error}") from None

    def remade(self, text):
        names = (x for x, number in re.findall(r'"([^"]*\.(\d+))_\d+"', text) if number in self.restored)
        kinds = {x["kind"] for x in (self.line, *map(self.buffers.get, names)) if x and x["op"] == "buf"}
        unread = self.line.get("who", "p") == "p" or self.line["op"] in ("bitcommit", "bitfold", "bitopen", "lanes")
        return unread and kinds <= {"planes", "int", "g127"}

    # The whole program

    def check_twin(self):
        """Both stacks must fold to one body under the same weights. The fold of what the root lacks comes first."""
        trees = {tree.keep: tree for tree in self.trees.values() if tree.keep}
        same = [name[10:] for name in trees if name.startswith("safeguard/")]
        need(
            2 * len(same) == len(trees) or self.header["safeguard"].startswith("root: rows alone, "),
            "the root lacks a commitment",
        )
        need(
            all(
                trees[name].mix == trees[f"safeguard/{name}"].mix
                and trees[name].shape[1] == trees[f"safeguard/{name}"].shape[1]
                for name in same
            ),
            "twins have other weights",
        )
        (body, *rest), drawn = self.bodies["weights"], min(m.time for name in same for m in trees[name].own_mix)
        need(
            [body] == self.bodies["safeguard"]
            and all(self.committed[self.sheet_of[out["b"]]] < drawn for out, *_ in rest),
            "twins fold apart",
        )

    def conclude(self):
        if not self.once and self.header.get("safeguard", "").startswith("root: "):
            self.check_twin()
        need(all(tree.tested for tree in self.trees.values()), "a commitment's columns or answers aren't tested")
        need(
            all(tree.joined or not tree.shape[1] for tree in self.trees.values()),
            "a commitment's folds aren't joined under coins of their own",
        )
        for tree in self.trees.values():
            folds = self.reach[tree.columns._replace(kind="positions")]
            need(
                all(tree.worked > self.committed[name] for kind, name in folds if kind == "sheet"),
                "positions come before the folded rows",
            )
            need(
                [rows for rows, _ in tree.shape[1]] != [1, 2] or tree.worked > self.message,
                "positions come before the last rows are shown",
            )
            need(
                max(self.spent["lengths", tree.line["z"]["b"]], default=0) < tree.length + self.cards,
                "a fold is tested at a greater length than its rate allows",
            )
        for stack in {tree.line["stack"] for tree in self.trees.values() if tree.running}:
            trees = [tree for tree in self.trees.values() if tree.line.get("stack") == stack]
            need(
                max(n for tree in trees for n in [0, *self.spent["lengths", tree.line["z"]["b"]]]) >= trees[0].length,
                "a fold isn't tested at its outside points",
            )
        shown = {tree.line.get("stack"): tree.shown for tree in self.trees.values()}
        need(
            self.header["toy"] or shown.get("safeguard", 0) <= shown.get("weights", inf) or self.compares_rows,
            "the safeguard's tails are spent before the weights'",
        )
        need(
            all(tree.mixes or not tree.shape[1] for tree in self.trees.values()),
            "a commitment has no random row weights",
        )
        for tree in (tree for tree in self.trees.values() if [rows for rows, _ in tree.shape[1]] != [1, 2]):
            rows = sum(rows for rows, _ in tree.shape[1]) * (1 if tree.line.get("woven") or tree.across else self.cards)
            need(
                sum(self.buffers[m.name]["n"] for m in tree.own_mix if m.name in self.buffers)
                >= (1 if tree.code else 2) * rows
                > 1
                or rows < 2,
                "rows have too few weights",
            )
        kept = [x for x in (*(x.line for x in self.trees.values() if x.keep), self.tie_line) if x]
        need(
            {x["stack"] for x in kept if x["tails"]} <= {*self.spent["tested on pads"]}
            and {x["stack"] for x in kept} <= {*self.spent["tested past tails"]},
            "a stack's fold isn't tested at its outside points",
        )
        if self.once:
            mixes = {m.time for tree in self.trees.values() if tree.line.get("salt") and tree.keep for m in tree.mixes}
            need(
                self.tie and mixes <= {m.time for m in self.tied} and min(mixes) > self.tie.time,
                "a copy's answers aren't joined under later row weights",
            )
            on_tails = {m.time for m, targets in self.reach.items() if ("weights", "tails") in targets}
            need(mixes | {m.time for m in self.tie_points} <= on_tails, "the tie leaves out the copy's pads")
        for mix in (m for tree in self.trees.values() for m in tree.mixes):
            need(
                all(mix.time > self.committed[name] for kind, name in self.reach[mix] if kind == "sheet"),
                "rows' values are committed after the random row weights",
            )
        need([*self.bare.values()] == [2], f"messages without masks: {self.bare}; only the two last totals may be")
        need(all(error < 1 for r in self.rounds for error in r.subsets.values()), "subset sums have no bits")
        for x in self.bounded:
            (_, sheet), common = x.areas, set.intersection(*(x.marks.get(key, set()) for key in x.areas))
            need(any(m.time > self.committed[sheet[0]] for m in common), "subset sums aren't held to bits")
            need(
                all(max(x.times[key], default=0) > self.committed[sheet[0]] for key in x.areas),
                "words or bits share a weight",
            )
            need(not x.chain or len(x.times[next(iter(x.areas))]) == 2, "the chain's sums share a weight")
        self.check_ends()
        self.check_index()
        self.weighing = defaultdict(list)
        for mark, targets in self.reach.items():
            for target in targets if mark.kind in COINS else ():
                self.weighing[target].append(mark)
        self.tick_of = {table: tick for tick in self.ticks for table in tick.places}
        need(len(self.tick_of) == sum(len(tick.places) for tick in self.ticks), "a table ticks twice")
        self.add_pieces()
        for tick, following in zip(self.ticks, self.ticks[1:] + [None]):
            tick.root = self.hashed[tick.Y]
            for table in tick.places:
                self.check_table(table, tick, following)
            need(
                not tick.untested
                and {("sheet", tick.u), ("table" if following else "words", tick.Y)} <= self.reach[tick.zeta],
                f"{tick.tag}: u isn't held to the check sums",
            )
            if tick.numbering.block:
                self.check_absent(tick)
            self.check_samples(tick)
            self.check_riders(tick)
            need(tick.apart or not tick.toss, f"{tick.tag}: drawn places share a weight on u")
            tick.draw.error += (1 - 1 / tick.g) ** (tick.times * (tick.e + 1))
            for its_round in tick.folds:
                its_round.error += (tick.e + 1) / PRIME
        if self.one_fold and not self.header["toy"]:
            self.count_single_folds()
        if self.roots:
            self.check_binary()
        need(bool(self.tape) == ("tape" in self.header), "no hand-over")
        if self.tape:
            self.check_tape()
        self.check_listed()
        self.check_sets()
        self.check_late()
        for target, marks in self.weighing.items():
            need(
                target[0] not in ("table", "weights") or min(m.time for m in marks) > self.fixed(target),
                f"{target[1]} is weighed by {min(marks, key=lambda m: m.time)}, drawn before it is fixed",
            )
        last = [x for x in self.heard if x[0] not in ("check", "input", "reveal")][-1]
        need(last[:3:2] == ("work", "v"), "the last message isn't hashed")

    def rules_on(self, *targets, after=0, kind="rule"):
        return [
            m
            for m in self.weighing.get(targets[0], ())
            if m.kind == kind and m.time > after and self.reach[m] >= set(targets)
        ]

    def check_table(self, table, tick, following):
        def require(condition, complaint):
            need(condition, f"{tick.tag}: {table} {complaint}")

        require(table in tick.left, "has no subset sums")
        left = tick.left[table]
        require(
            min(tick.psi[table], left.time) > max(tick.root, *(self.fixed(("table", t)) for t in tick.places)),
            "has subset sums from before the near matrix is fixed",
        )
        require(
            tick.asked > max(tick.root, *(self.fixed(("table", t)) for t in tick.places)),
            "has samples at points from before the near matrix is fixed",
        )
        require(
            left.kind in ("rule", "chain")
            and list(tick.left.values()).count(left) == 1
            and ("sheet", tick.z) in self.reach[left],
            "has no subset sums of its own",
        )
        require(table in tick.copies, "has no drawn copy")
        (copy, draws), u = tick.copies[table], ("sheet", tick.u)
        drawn = set.intersection(*(self.reach[draw] for draw in draws))
        require(
            copy in self.hashed and (copy in following.places if following else table in self.hashed),
            "has an untested copy",
        )
        folds = self.rules_on(
            ("table" if following else "words", copy),
            u,
            after=self.hashed[copy],
            kind="pair" if tick.sides > 1 else "rule",
        )
        require(u in self.reach.get(tick.toss, drawn) and folds, "has a copy that isn't held to u")
        self.spent["to u"] += self.rules_on(("table", copy), u)  # These stand for no rule of the function.
        if table in self.under:  # Only a copy whose terms all speak of the near matrix may differ from its words.
            free = (self.hashed[table] == tick.root or not following and self.hashed[table] > tick.root) and any(
                table == name for other in self.ticks for name, _ in other.copies.values()
            )
            require(
                free or self.rules_on(("table", table), ("words", table), after=tick.root), "isn't linked to its words"
            )
            held = ("table", copy) if following else ("words", copy)
            require(
                ("words", table) in drawn
                and self.rules_on(held, ("words", table), after=self.hashed[following.Y if following else copy]),
                "has a copy that isn't held to its words",
            )
        else:
            require(table not in self.hashed, "is hashed under no binary root")

    @kept
    def fixed(self, target):
        """The line after which a table's reference can't change. What a prescribed table reads shows at its copy."""
        kind, name = target
        if kind != "table" or name in self.hashed:
            return self.committed[name] if kind == "weights" else self.hashed[name] if kind == "table" else 0
        if codes := [words for m in self.rules_on(target) for kind, words in self.reach[m] if kind == "words"]:
            return max(map(self.hashed.get, codes))
        need(name in self.tick_of[name].copies, f"{name} has no drawn copy")
        copy = "table", self.tick_of[name].copies[name][0]
        rules = [m for m in self.rules_on(copy) if m.time < self.tick_of[copy[1]].read[copy[1]]]  # those of step 2
        rules = [m for m in rules if all(m.time != prime.time for prime in self.primes.values())]  # see check_sources
        return max((self.fixed(t) for m in rules for t in self.reach[m] - {copy}), default=0)

    def target(self, x):
        return (
            ("weights", x.handle.keep)
            if isinstance(x, dict)
            else ("table", self.named.get(name := (x.planes or x.handle.planes).buffer.name, name))
        )

    def find_rules(self, F):
        """Each of a function's rules has a coin of its own that weighs just what it reads, and so has each rule's copy."""
        target = self.target
        late, primes = {("prime", "a drawn prime")}, {prime.time for prime in self.primes.values()}

        @cache
        def absent(x):
            """Whether it reads weights that this model of a class lacks. Another model's audit sees its rules."""
            terms = x.definition.terms if hasattr(x, "definition") else x.terms
            return (
                any(not getattr(a.size, "live", 1) for a in x.axes)
                if hasattr(x, "commitment")
                else any(y is not x and absent(y) for t in terms for y, _ in t.factors)
            )

        @cache
        def live(x):
            """Whether some term has all its axes in this model."""
            terms = x.definition.terms if hasattr(x, "definition") else x.terms
            terms = [
                t
                for t in terms
                if all(getattr(v.size, "live", 1) for v in (*x.axes, *t.variables, *getattr(x, "holds", ())))
            ]
            return any(all(y is x or live(y) for y, _ in t.factors) for t in terms)

        def unread(key, tensors):
            self.unread_by |= {
                (key, x.name if isinstance(x, dict) else (x.planes or x.handle.planes).buffer.name) for x in tensors
            }

        def reads(a, *key):
            unread(key, a.reads - (own := set() if self.region_of and not live(a) else a.reads))
            return key, own

        self.unread_by = {
            ("rule", i) for i, (a, _) in enumerate(F.joined) if self.once and absent(a)
        }  # in a model that lacks some parts
        wanted = [
            ({*map(target, (rule := reads(a, i))[1])} | (late if a in F.exact_rules else set()), 0, rule)
            for i, (a, _) in enumerate(F.joined)
            if not (self.once and absent(a) or getattr(a, "never", False) and not live(a))
        ]
        wanted += [
            ({*map(target, a.reads)} | late, self.tick_of[target(t)[1]].root, None)
            for t in F.tables + F.exact_copies
            for a in t.exact_rules
        ]
        self.check_sources(F, target)
        # with copies
        reaches = [
            a.reach
            for a in [*(a for t in 2 * F.tables for a, _ in t.wholes), *(a for a, bits in F.joined if bits)]
            if a.reach and live(a)
        ]
        narrow = sorted(self.spent["width", Z] for Z in self.tested_in.values() if ("narrow", Z) in self.spent)
        need(
            len(narrow) >= len(reaches) and all(x <= y for x, y in zip(narrow, sorted(reaches))),
            "whole numbers are tested beyond their reach",
        )
        need(
            max(self.spent["ring"], default=0) <= (F.engine.whole_range or 0),
            "whole numbers may be larger than the rules assume",
        )
        for t in (t for t in F.tables if t.coded):
            tick, words = self.tick_of[target(t)[1]], ("words", t.coded.planes.buffer.name)
            copy, draws = tick.copies[target(t)[1]]
            ties = self.rules_on(("table", copy), words, after=self.hashed[copy])
            need(self.rules_on(target(t), words, after=tick.root), f"{t} isn't linked to its words")
            need(
                all(words in self.reach[draw] for draw in draws)
                and any(("words", copy) not in self.reach[m] for m in ties),
                f"the copy of {t} isn't held to its words",
            )
        ruled = {(self.pieces.get(spot, (0, spot and spot[0]))[1], kind): n for (spot, kind), n in self.ruled.items()}
        for i, t in enumerate(F.tables):
            rules = [reads(a, i, j) for j, a in enumerate(t.rules + [a for a, _ in t.wholes])]
            if target(t)[1] not in self.tick_of:
                need(self.region_of and not any(own for _, own in rules), f"{t} doesn't tick")
                self.unread_by.add((i, t.name))
            if target(t)[1] in self.tick_of:
                h = t.handle
                for name in (
                    [target(t)[1], *self.tick_of[target(t)[1]].copies[target(t)[1]][:1]]
                    if t.coded or not t.hashed
                    else [target(t)[1]]
                ):
                    R = self.tick_of[name].R.get(name, h.G.axes["row"])
                    slots = (
                        h.slots if R >= h.slots * h.width else max(R // (h.width + 3), 1)
                    )  # A copy may lie in pieces.
                    need(
                        ruled.get((name, True), 0) >= len(t.entry_rules) * slots
                        and ruled.get((name, False), 0) >= R - h.slots * h.width,
                        f"{name} lacks entry rules, or has free rows",
                    )
            if t.hashed or target(t)[1] not in self.tick_of:
                continue
            tick = self.tick_of[target(t)[1]]
            copy = tick.copies[target(t)[1]][0]
            for rule in rules:
                wanted.append(({*map(target, rule[1])}, tick.root, rule))
                wanted.append(
                    (
                        {("table", copy) if x is t else target(x) for x in rule[1]},
                        self.hashed[copy],
                        ((*rule[0], 0), rule[1]),
                    )
                )
        steps = [r.time for r in self.rounds]  # All models of a class toss alike.
        self.seen = {
            t.handle.planes.buffer.name: bisect(steps, self.hashed[target(t)[1]])
            for t in F.tables
            if target(t)[1] in self.hashed
        }
        found, self.asked = defaultdict(list), {rule[0] for *_, rule in wanted if rule and rule[1]}
        for mark in sorted({m for m in self.reach if m.kind == "rule"} - {*self.spent["to u"]}, key=lambda m: m.time):
            if all(kind != "words" for kind, _ in self.reach[mark]):
                found[
                    frozenset(t for t in self.reach[mark] if t[0] != "sheet") | (late if mark.time in primes else set())
                ].append(mark.time)
        for targets, after, rule in sorted(wanted, key=lambda w: (not found[frozenset(w[0])], -w[1], len(w[0]))):
            if self.region_of and not (targets and found[frozenset(targets)]):  # Some terms are empty.
                own = targets - {*map(target, rule[1])} or {target(F.tables[rule[0][0]]) for _ in rule[0][1:]} & targets
                part = max(
                    (x for x in found if found[x] and own <= x < targets and found[x][-1] > after),
                    key=len,
                    default=frozenset(),
                )
                unread(rule[0], [x for x in rule[1] if target(x) in targets - part or not part])
                if not (targets := part):
                    continue
            times = found[frozenset(targets)]
            self.seen[rule and rule[0]] = min(
                bisect(steps, after or max(times, default=0)), self.seen.get(rule and rule[0], inf)
            )
            need(
                times and times.pop() > after,
                f"a rule on {sorted(name for _, name in targets)} is missing or too early; "
                f"the nearest differs in {min((x ^ targets for x in found if found[x]), key=len, default='all')}",
            )
        return len(wanted)

    def check_sources(self, F, target):
        """One exact rule may serve many copies, so only the function can say what their tables read."""
        sources = {copy.source: copy.source.sources() for copy in F.exact_copies}
        need(
            all(t.hashed or t in sources for t in F.tables if t.exact_rules),
            "a table has exact rules, and its copy none",
        )

        @cache
        def fixed(x):
            return max([self.fixed(target(x)), *map(fixed, sources.get(x, ()))])

        for copy in F.exact_copies:
            t, read = copy.source, sources[copy.source]
            reached = set().union(*(self.reach[m] for m in self.rules_on(target(copy))))
            need({*map(target, read)} <= reached, f"the copy of {t} has no rules on all that it reads")
            need(
                min(self.tick_of[target(t)[1]].asked, *(m.time for m in self.weighing[target(t)])) > fixed(t),
                f"{t} is weighed before what it reads is fixed",
            )
            early = {m.time for m in self.rules_on(target(t)) if m.time < self.tick_of[target(t)[1]].root}
            need(
                t.coded or early <= {prime.time for prime in self.primes.values()},
                f"a term waits on the loose planes of {t}",
            )

    def errors(self):
        """Each round's, with its work and without. A join's degree is at most 48."""
        errors = [
            (r.error + r.positions + sum(r.subsets.values()) + min(len(r.joins), 48) / r.coins, 2.0**-r.bits)
            for r in self.rounds
        ]
        errors += [(error, 1) for error in self.standing.values()]
        return np.array([(e * w, e) for e, w in errors])
