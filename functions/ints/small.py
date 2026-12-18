# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The integer function's schedule for small proofs: fewer ticks, and one tree for several layers' weights.

    python3 -m functions.ints.small WEIGHTS OUT [--slots N] [--packed [--rows N] | --nested] [--ranges] [--set '{"byte_price": ...}']

writes OUT/proof.jsonl and OUT/setup.jsonl, or OUT/ranges.jsonl. Trees and Small are mixins, for Llama or a frame.

The defaults give Maverick a proof of 25 MB, and kit.py plans those. Prove it with --defer.
--turns N makes angles, bounds and widths for texts of N tokens, so that plans of all lengths up to N share the weights' ID. It is 8,192 but in toys.
--group N lays the weights as long requests do whose setting "group" is N, so that both plans can share a root of rows alone (plan/twin.py). It is 4 but in toys.
"""

import argparse
import json
import os
from dataclasses import replace
from functools import cache, partial
from itertools import cycle
from math import prod
from pathlib import Path
from types import SimpleNamespace

from functions.ends.rules import LINES
from functions.ints import schema
from functions.ints.as_text import constants, lineup
from functions.ints.frame import Framed
from functions.ints.ranges import Ranges
from functions.ints.rules import ROWS, TURNS, Llama, split
from functions.ints.settings import logit_bits, stream_code, weight_bits, weight_digits, weight_shapes
from plan.equation import LEAN, SMALLEST, TOY, priced
from plan import codes
from plan.extra import extra
from plan.function import axes
from plan.tensors import Table, Virtual, Weight, flat, size

SLOTS, HEAD_ROWS = 43, 23 * 1024  # on a card, and in one turn of the head
ENGINE = (
    SMALLEST
    | LEAN
    | dict(widest_rider=ROWS, across=True, weight_running=2**28, running_width=512, byte_price=35_500)
)
FIRSTS, QKV = ("first_k", "first_v"), ("q", "k", "v")
REPEATED = {
    "output": (12, "out", "second_sums"),
    "project": (25, "q", "k", "v", "q_sum"),
}  # a call's cost, and what for


LATER = 2  # It suits schedules in which those tables reach further into the next group; the weights' ID depends on it


class Trees:
    def __init__(self, settings, *args, layers_a_tree=2, group=0, **options):
        self.layers_a_tree, self.layers_a_group = layers_a_tree, settings.get("group", group)
        super().__init__(settings, *args, **options)

    def schedule(self, layers):
        self.numbers = range(*layers or [len(self.settings["layers"])])
        super().schedule(layers)

    def tree_of(self, i, key):
        """Attention's weights close a tick after the neurons', so they go with the next layer's.
        In long requests those of q, k and v close after their group's tables for earlier chunks."""
        if (n := self.layers_a_group) and key in QKV:
            i += n - 1 - i % n + LATER
        return (
            "firsts"
            if key in FIRSTS
            else f"tree{min(i + (key in (*QKV, 'o')), self.numbers[-1]) // self.layers_a_tree}"
        )

    @cache
    def tree(self, name):
        def rows_and_columns(on):
            cuts = [k for k in range(1, len(on)) if size(on[:k]) % self.F.card.size == 0]
            k = max((k for k in cuts if size(on[k:]) % 2**13 == 0), default=cuts[0])
            return on[:k], on[k:]

        return self.F.weights(
            name,
            {
                f"layer{i}/{key}": (
                    *rows_and_columns(flat(on)),
                    weight_digits(key, self.settings, self.settings["layers"][i]),
                )
                for i in self.numbers
                for key, on in self.shapes(i).items()
                if self.tree_of(i, key) == name
            },
        )

    def weights(self, i):
        return {key: self.tree(self.tree_of(i, key))[f"layer{i}/{key}"] for key in self.shapes(i)}


class Small(Trees):
    """'pattern' gives the ticks after each pass, over and over, with at least one in two layers. With 'late',
    the tables of attention and the neurons are laid just before their tick, from q, k and the matrices' sums.
    'ahead' of the experts' matrices begin their upload before a tick, and the others after its sum-checks.
    'room' is a card's memory in GB, less scratch. To fit it, 'frugal' also repeats attention's matrices."""

    copier = None  # if set, what makes the neurons' copies

    def __init__(self, *args, pattern=(0, 1), late=False, at_once=13, ahead=0, room=79.5, frugal=False, **options):
        self.pattern, self.late, self.at_once, self.ahead, self.frugal = cycle(pattern), late, at_once, ahead, frugal
        self.due, self.unhashed, self.unfetched, self.reruns, self.spent = [], [], [], [], set()
        super().__init__(*args, **options)
        self.F.save_memory(1e9 * room)

    def schedule(self, layers):
        F, settings, self.name = self.F, self.settings, "start"
        assert not layers, "small proofs are of whole models"
        self.numbers, ends = range(len(settings["layers"])), self.ends()
        weights = [self.weights(i) for i in self.numbers]
        given, ends.at_once = ends.embed(), self.at_once
        F.fetch(
            *(x for w in weights[:2] for x in self.stage(w, "attention", "plain")), *self.experts(0), *self.experts(1)
        )
        stream = self.outer_norm(given, self.length(1 << weight_bits("embedding", settings, {}) - 1), settings["start"])
        self.hash_stream(stream, ends.safeguard)
        self.queue([stream.table], ends.embedding.values())

        for i, w in enumerate(weights):
            self.name, layer = f"layer{i}", settings["layers"][i]
            with F.tag(self.name):
                self.unfetched += [
                    x for later in weights[max(i + 1, 2) : i + 2] for x in self.stage(later, "attention", "plain")
                ] + self.experts(i + 2)[self.ahead :]
                F.wait(*self.stage(w, "attention"))
                self.queue([], [], [self.remaking(stream.features)])
                heads = self.project(stream, w, layer)
                o = self.attend(heads, layer)
                sums = [a for role, a in vars(heads).items() if role.endswith("_sum")]
                self.queue([o.table], [o.scores], [*heads.tables, *sums], [w[key] for key in QKV + FIRSTS])
                self.ticks(next(self.pattern))

                middle, bound = self.output(stream, o, w, layer)
                inner = self.inner_norm(middle, bound.length, w, layer)
                F.wait(*self.stage(w, "plain"), *self.experts(i))
                F.fetch(*self.experts(i + 2)[: self.ahead])
                end, bound, neurons = self.neurons(middle, bound, inner, w, layer)
                last = [self.remaking(stream.x, o.lowered), *stream.hashed, *o.hashed, *inner.hashed, w["o"]]
                capped = sum(stream.scale.number([plane]) for plane in stream.scale.fields["over"])
                stream = self.outer_norm(end, bound.length, layer["outer"])
                self.hash(*inner.hashed)
                self.hash_stream(stream, ends.safeguard, capped, last)
                self.queue(
                    [stream.table],
                    neurons,
                    [
                        inner.lay,
                        self.remaking(*inner.stores),
                        inner.table,
                        *(w[key] for key in w if key not in (*QKV, *FIRSTS, "o")),
                    ],
                    last,
                )
                self.ticks(next(self.pattern))
                F.fetch(*self.unfetched)  # if this layer had no tick
                self.unfetched = []
        self.end(ends, stream)

    def experts(self, i):
        """Those that layer i waits for."""
        return self.stage(self.weights(i), "routed") if i in self.numbers else []

    def end(self, ends, stream):
        """The head's turns share the ticks that the last layers still need."""

        def tick(*tables):
            self.queue(tables)
            self.ticks(1)

        with self.F.tag("end"):
            self.F.fetch(ends.head)
            self.ticks(len(self.due) - 2)  # The large tables make room.
        if (
            self.F.plan and self.F.engine.settings.widest_sums > ENGINE["widest_rider"]
        ):  # Riders would keep the head's ticks as wide.
            self.F.engine.settings = replace(self.F.engine.settings, widest_rider=ENGINE["widest_rider"])
        ends.judge(self.head_input(stream), tick)
        with self.F.tag("end"):
            self.ticks(len(self.due) - 1)  # finish() takes the hashed tables.

    def hash(self, *tables):
        """They wait for the next root A."""
        self.unhashed += tables

    def run(self, name, args, reads, writes):
        def like(a, name, more=0):
            return self.F.buffer(f"{a.name}/{name}", "int", a.axes, digits=a.array.buffer.digits + more)

        def run(name, args, reads, writes):
            super(Small, self).run(name, args, reads, writes)
            if self.frugal and name in REPEATED:
                p.repeatable(REPEATED[name][0], [a for role, a in F.arrays(writes).items() if role in REPEATED[name]])

        F, p = self.F, self.F.program
        if self.late and "q_sum" in writes:
            tables, sums = (
                {role: writes[role] for role in roles} for roles in (("queries", "keys"), ("q_sum", "k_sum"))
            )
            if self.K is self.Q:  # With a k and v for every head, their sums are too large to keep.
                tables["k_sum"], sums["k_sum"] = sums["k_sum"], like(sums["k_sum"], "early")
                kept = {role: x for role, x in reads.items() if role != "wq"} | {"q_sum": sums["q_sum"]}
            else:
                sums["v_sum"] = like(writes["k_sum"], "v", "x" in reads)
                kept = sums | {role: x for role, x in reads.items() if role not in ("features", "x", "wq", "wk", "wv")}
            self.queue([], [], [lambda: run(name, args, kept, tables)])
            return run(name, args, reads, {role: x for role, x in writes.items() if role not in tables} | sums)
        if not self.late or name not in ("attend", "neurons"):
            return run(name, args, reads, writes)
        if name == "attend":
            second, large = name, [
                role for role in ("scores", "coarse", "fine", "P", "at_top", "codes") if role in writes
            ]
            first = {
                "tops": F.buffer(
                    f"{self.name}/tops", "raw", 8 * size((self.slot, self.query, *self.H)) * (32 * self.span.size + 96)
                )
            }
            kept, recipes = {
                role: x
                for role, x in (reads | writes).items()
                if role not in ("v", *writes) and "sums" not in role or role == "row_top"
            } | first, []
        else:
            halves = [half for half in ("", "routed_") if half + "h" in writes]
            second, large = "activate", [half + role for half in halves for role in ("table", "a", "b", "s", "h")]
            kept = {
                half + role: writes.get(half + role) or like(writes[half + "u"], "gate")
                for half in halves
                for role in ("gate_sums", "u")
            }
            first = kept | {half + "h": like(writes[half + "h"], "early") for half in halves}
            recipes = [
                (second, cost, kept, [half + role for half in halves for role in roles])
                for cost, roles in ((1, "abs"), (3, "h"))
            ]
            if self.copier:
                recipes = [(second, 1, kept, recipes[0][3] + recipes[1][3])]
                for half in halves:
                    writes[half + "table"].copier = self.copier(F, args, half, writes | kept)
        run(name, args, reads, {role: x for role, x in writes.items() if role not in large} | first)

        def rerun():
            run(second, args, kept, {role: writes[role] for role in large})
            if recipes:
                p.optional()
            for call, cost, inputs, outputs in recipes:
                with p.recipe(cost):
                    p.call(f"ints_{call}", args, F.arrays(inputs), F.arrays({role: writes[role] for role in outputs}))

        self.reruns.append(rerun)

    def remaking(self, *tensors):
        return lambda: self.F.drop(*tensors)

    def queue(self, *chain):
        """Link k is for the k-th tick from now: tables and weights to close, tensors to settle, and steps to take first."""
        self.due += [[] for _ in chain[len(self.due) :]]
        for k, link in enumerate(chain):
            self.due[k] += [(self.name, x) for x in link]
        for rerun in self.reruns:  # The neurons' goes first, since their gates' sums then die.
            self.due[1].insert(0, (self.name, rerun))
        self.reruns = []

    def ticks(self, count):
        F, name = self.F, self.name
        for _ in range(count):
            due = self.due.pop(0)
            for self.name, step in due:
                if callable(step):
                    step()
            tables, weights, tensors = ([x for _, x in due if isinstance(x, kind)] for kind in (Table, Weight, Virtual))
            self.spent.update(weights)
            for t in tables:
                t.long_ticks = True
            done = dict.fromkeys(w.commitment for w in weights if self.spent.issuperset(w.commitment.values()))
            F.settle(*tensors)
            with F.tag("tick"):
                F.tick(*tables, open=list(done), hash=[t for t in self.unhashed if not t.fixed], fetch=self.unfetched)
            self.name, self.unhashed, self.unfetched = name, [], []


class SmallLlama(Small, Llama):
    pass


class SmallFramed(Small, Framed):
    pass


class SmallRanges(Trees, Ranges):
    pass


def entries(s):
    """About those of all weights."""
    files = (weight_shapes(s["shape"], x, stream_code(s)).values() for x in s["layers"])
    return sum(prod(n) for own in files for n in own) + 4 * s.get("words", {}).get("lines", LINES) * s["shape"]["width"]


def by_card(w, cards):
    """The layout's text spells heads as that of long requests does."""
    if not (heads := [a for a in w.axes if a.base.startswith("head")]) or size(heads) % cards:
        return None
    home, *own = axes(head0=cards), *split("head1", size(heads) // cards, 2, 2)
    at, ends = w.axes.index(heads[0]), w.rows[-1:] == (heads[-1],) and size(heads) == cards
    new = (*w.axes[:at], home, *own, *w.axes[at + len(heads) :])
    k = len(w.rows) if at >= len(w.rows) else at + 1 if ends else len(w.rows) + 1
    return SimpleNamespace(rows=new[:k], columns=new[k:], axes=new)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("weights", type=Path)
    parser.add_argument("out", type=Path)
    for name, default in ("cards", 8), ("slots", SLOTS), ("positions", 1024), ("rows", 0), ("group", None), ("turns", None):
        parser.add_argument(f"--{name}", type=int, default=default)
    for flag in "packed", "nested", "ranges", "toy", "spread":
        parser.add_argument(f"--{flag}", action="store_true")
    parser.add_argument(
        "--listed", action="store_true", help="as for a kit: codes and layouts must be those of this tree"
    )
    parser.add_argument(
        "--safeguard", type=json.loads, default={}, help="settings of functions/ends/safeguard.py, or null"
    )
    parser.add_argument("--set", type=json.loads, default={}, help="other settings of Small or the engine")
    o = parser.parse_args()
    settings, options = json.loads((o.weights / "settings.json").read_text()), priced(
        ENGINE, (o.packed or o.nested) and not o.ranges, 9 if o.rows == 2 * o.positions else 6
    )
    if long := o.spread and not o.ranges:
        long = extra("functions.planes.small")
        if why := long.refusal(settings, o) if long else "long requests aren't in this tree":
            parser.exit(2, why + "\n")
    if o.listed or "limits" not in settings:
        schema.check(settings, o.listed)
    usual = not (o.toy or "limits" in settings)
    o.group = 4 * usual if o.group is None else o.group
    options |= {
        "group": o.group,
        "turns": (turns := settings.get("chunk", TURNS * usual) * (not long) if o.turns is None else o.turns),
        "late": True,
        "room": 76,
        "ahead": int(o.positions <= 2048),
        "at_once": max(HEAD_ROWS // o.positions, 1),
    }
    long or o.positions > 1024 or os.environ.setdefault("PEAK", "16e9")
    if usual and (n := entries(settings)) <= codes.ROWS * ENGINE["weight_running"] // 2:
        options |= codes.sized(n, 0, ENGINE["weight_running"])
    if long:
        options |= long.chosen(o)
    if o.rows and not o.ranges:
        options |= {"rows": o.rows, "at_once": -(-HEAD_ROWS // o.rows)}
    if logit_bits(settings) <= 32 and not (o.nested or o.ranges):
        options["slopes"] = 2**26
    options |= (
        (TOY | {"weight_rate_bits": 1, "weight_tails": 256} if o.toy else {})
        | o.set
        | {"safeguard": o.safeguard, "toy": o.toy}
    )
    o.out.mkdir(parents=True, exist_ok=True)
    if o.ranges:
        F = SmallRanges(
            settings,
            o.cards,
            1,
            32,
            **{key: x for key, x in options.items() if key not in ("pattern", "late", "room", "at_once", "ahead")},
        ).named()
    else:
        F = (
            model := (SmallFramed if "limits" in settings else long.SmallWhole if long else SmallLlama)(
                settings, o.cards, o.slots, o.positions, packed=o.packed, nested=o.nested, **options
            )
        ).named()
    if long:
        long.line_up(F, settings, o, model)
    elif F.engine.settings.laid and "limits" not in settings:
        F.lineup = lineup(settings, o.cards, o.positions, turns := settings.get("chunk", turns))
        assert not turns or constants(json.dumps(settings), turns).endswith(F.lineup.encode())
        F.laid_like = {w.name: by_card(w, o.cards) for c in F.commitments for w in c.values()} if turns else {}
    F.further = F.program.owned and partial(long.write_own, F, o)
    F.finish(o.out / ("ranges.jsonl" if o.ranges else "proof.jsonl"), setup=None if o.ranges else o.out / "setup.jsonl")
    print(report := F.report())
    if F.further and F.further() and "FAILS" not in report:  # A kit's audit doesn't see that file.
        parser.exit(1, "The prover's own file fails its audit.\n")


if __name__ == "__main__":
    main()
