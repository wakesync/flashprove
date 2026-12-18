# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The state-space mixer's rules (FUNCTION.md)."""

from itertools import count

import numpy as np

from functions.exact.gadgets import dot, states
from functions.exact.sites import ROWS, Sums, two
from functions.hybrid.scan_folds import Folds
from functions.hybrid.scan_format import *
from plan.function import axes
from plan.tensors import flat, size
from statement.fixed import strict

TOY = {"scan_heads": 4, "groups": 2}
READERS = {"scan_z": "", "scan_bc": "", "scan_x": "", "scan_g": "middle"}
HASHED = "scan_g"
BITS = ()
WAITS = dict.fromkeys("scan_z scan_x scan_bc scan_step".split(), 1)


def curve(F, c, t, name, piece, r):
    def lay(i, a, cut):
        F.rule((field := getattr(t, f"{name}{i}")) - a)
        return field[cut:]

    return c.run(lambda values: dot(piece, values), lambda n: r[c.places - n :], lay)


def spelled(c, octave, piece, r):
    return 2**c.places * dot(piece, count()) + r + 2**LOG * octave


class Scan:
    def scan_axes(self):
        c, F, (_, _, span, pos), keyspan, key = self.config, self.F, self.T, self.keyspan, self.key
        assert (
            not c.get("nested")
            and span.size <= 256
            and c["scan_heads"] % (2 * c["groups"]) == 0
            and c["scan_heads"] * CHANNELS < 2**14
        )
        self.group, *self.members = self.heads = axes(
            group=c["groups"], fellow=c["scan_heads"] // c["groups"] // 2, twin=2
        )
        self.channels, self.states = axes(channel1=2, channel2=32), axes(state1=4, state2=32)
        self.tap, self.which, self.edge, back = axes(tap=TAPS, either=2, edge=WINDOWS, back=2)
        n = max(span.size, 32)
        self.mark = axes(marks=2, mark=n // 2) if n > c.get("marks", 128) else (axes(mark=n),)  # A place holds so many.
        assert size(self.mark) == n
        self.position, self.keys = (span, pos), (keyspan, key)
        self.X, self.BC = (self.heads, self.channels), (self.which, self.group, self.states)

        starts = self.layout.starts() if self.layout else F.public(span, np.eye(span.size, dtype=int)[0])
        self.opening = starts * F.public(pos, np.eye(32, dtype=int)[0])
        spans = np.arange(span.size) - np.c_[:2]
        own = (
            self.layout.once(1 - F.public(back, [0, 1]) * starts, (self.T[:3], back))
            if self.layout
            else F.public((back, span), 1 * (spans >= 0))
        )
        own *= F.map((back, span), keyspan, spans.clip(0))
        lags = (np.arange(32) - np.c_[:TAPS][::-1]) % 64
        self.recent, self.last = (
            (own * F.map((more, pos), (back, key), x)).sum(back) for more, x in ((self.tap, lags), ((), lags[-2]))
        )

        def pairs(a, b, test):
            return F.public((a, b), 1 * test(*np.indices((a.size, size(flat(b))))))

        same = pairs(keyspan, span, np.equal)
        self.itself, self.before = same * pairs(key, pos, np.equal), pairs(keyspan, span, np.less) + same * pairs(
            key, pos, np.less
        )
        self.under = (
            pairs(keyspan, self.mark, np.less),
            pairs(keyspan, self.mark, np.equal),
            pairs(key, self.mark, np.less),
        )

    def scan_shapes(self):
        D, small = self.D, {"scan_gain": self.X}
        for part, on in ("x", self.X), ("bc", self.BC):
            small |= {f"scan_{part}_taps": (on, self.tap), f"scan_{part}_bias": on}
        return {
            "scan_x": (self.X, D),
            "scan_bc": (self.BC, D),
            "scan_z": (self.X, D),
            "scan_step": (self.heads, D),
            "scan_out": (D, self.X),
        } | {key: self.split(on) for key, on in small.items()}

    def scan_words(self):
        return {
            "scan_bias": self.heads,
            "scan_skip": self.heads,
            "scan_rate": (self.heads, self.numbers[1]),
            "scan_numbers": self.numbers,
        }

    def scan_once(self, key, w):
        F, once, (number, piece), widest = self.F, self.once, self.numbers, size(flat((self.members, self.channels)))
        if key == "scan_rate":
            once.within(once.bf16(w, -RATE, RATE, LOG).sum(piece), -RATE << LOG, RATE << LOG)
        if key == "scan_numbers":
            once.within(
                (totals := once.bf16(w, 0, widest, 64).sum(piece)) - F.public(number, [1 << 64, 1]), 0, widest - 1 << 64
            )
            # Epsilon is at least 2^-20, which keeps g's floor small.
            once.room((F.public((self.which, number), [1, 0, -1, 2**20]) * totals).sum(number), widest << 84)
            if strict(F, "width"):
                F.rule(totals.at({number: 0}) - (widest << 64))
        return key in ("scan_rate", "scan_numbers")

    def by_token(self, features):
        return flat((self.T[:3], features, self.T[3]))

    def bits(self, name, features, wait, slots=(), more=()):
        """A hashed table whose lanes are positions."""
        t = self.F.table(
            f"{self.prefix}scan_{name}",
            (self.T[1:3], features, more),
            slots,
            self.T[3],
            fields(size(self.position))[name],
            chunk=(features, more),
            hashed=True,
            rows=ROWS,
        )
        t.of_scan = True
        self.sites.unhashed.append(t)
        self.due[wait].append(t)
        return t

    def earlier(self, a):
        return a.at({self.position: self.keys})

    # The steps

    def step(self, n, w, s):
        """Returns the step's logarithm, and the margins that show where its argument lies."""
        F, sides, seats = self.F, (self.which, self.heads), axes(side1=-(-size(self.heads) // 64), side2=4, side3=32)
        [margin] = self.sites.table(self.prefix + "scan_margins", ["scan_margin"], self.T, seats, hashed=True).sites
        self.due[0].append(margin.table)
        piece, power = states(s, s.piece), states(s, s.power)
        s.never(
            *(
                f
                for e, state in enumerate(power)
                for f in (state, dot(piece, [int(e < 2 if own is None else own != e) for own in WIDTHS]))
            )
        )
        s.never(piece[0] + piece[-1], s.r)
        width, unit = dot(power, map(two, count())), two(-STEP.places)
        t = ((n.tensor * w["scan_step"]).sum(self.D) + self.word("scan_bias")) * OCTAVES * two(-23)
        within = t - (dot(piece, BASES) * 2**STEP.places + s.r) * width * unit
        room = F.public(self.which, [1, 0]) * (piece[0] * 2**FAR) + F.public(self.which, [0, 1]) * (
            (width - piece[0] * 2 ** WIDTHS[0]) * unit + piece[-1] * 2**FAR
        )
        seated = F.map(sides, seats, range(2 * size(self.heads)))
        margin.equals((seated * (F.public(self.which, [1, -1]) * within + room)).sum(sides))
        F.exact(
            (F.public(seats, 1 * (np.arange(size(seats)) // size(self.heads) == 1)) * margin.forms["zero"]).sum(seats)
        )
        return curve(F, STEP, s, "log", piece, s.r) + 2**LOG * dot(power, count()), margin

    def decay(self, log, d):
        """In units of 2^-DEPTH."""
        faint, *octave, full = states(d, d.octave)
        d.never(1 - faint, d.below, 1 - full, d.above)
        whole, piece = dot([faint, *octave, full], count(FAINT - 1)) - d.below + d.above, states(d, d.piece)
        self.F.exact(log + self.word("scan_rate").sum(self.numbers[1]) * 2**LOG - spelled(DECAY, whole, piece, d.r))
        return curve(self.F, DECAY, d, "decay", piece, d.r) * dot(octave, map(two, count())) + full * (
            WINDOWS * BUCKET << DEPTH
        )

    def walk(self, decay, d, marks):
        """Returns the depth without its low bits, and each key's window: 2^-BUCKET to the number of buckets since, or 0."""
        F, edge, mark = self.F, self.edge, self.mark
        octave, piece, jump = states(d, d.depth), states(d, d.depth_piece), states(d, d.jump)
        depth = spelled(QUERY, dot(octave, count()), piece, d.depth_r)
        F.rule(d.u - curve(F, QUERY, d, "query", piece, d.depth_r) * dot(octave[::-1], map(two, count())))

        # An age counts the tokens since a window's first. The marks spell that one, or 0 if it is the token itself.
        digits, old = [4 ** (k * len(d.age0.coefs)) for k in range(WINDOWS)], [
            sum(jump[: k + 1]) for k in range(WINDOWS)
        ]
        before, number = [getattr(d, f"age{k}") for k in range(WINDOWS)], F.public(mark, range(size(mark)))
        position = F.public(self.T[2], range(0, size(self.position), 32)) + F.public(self.T[3], range(32))
        ages = position * dot(old, digits) - (F.public(edge, digits) * number * (32 * marks.high + marks.low)).sum(
            edge, mark
        )
        F.rule((marks.high + 2 * size(mark) * marks.low).sum(mark) - 1 - 2 * size(mark))
        if size(mark) > 32:
            F.rule((F.public(mark, 1 * (np.arange(size(mark)) > 31)) * marks.low).sum(edge, mark))
        F.rule(ages - sum(jump[k] * dot([age + 1 for age in before], digits[k:]) for k in range(WINDOWS)))
        F.rule(dot(before, digits) - (self.last * self.earlier(ages)).sum(self.keys))
        fine, lost = depth * 2 ** (DEPTH - LOG) + d.low, WINDOWS * BUCKET << DEPTH
        F.rule(
            fine
            + dot(jump, count()) * (BUCKET << DEPTH)
            - (self.last * self.earlier(fine)).sum(self.keys)
            - (1 - self.opening) * decay
            - self.opening * lost
        )

        lists = {
            name: F.buffer(f"{self.prefix}scan_{name}", "list", self.by_token((self.heads, edge)))
            for name in ("high", "low")
        }
        high, low = (getattr(marks, name).hot(mark, lists[name]) for name in lists)
        ahead = (high * self.under[0]).sum(mark) + (high * self.under[1]).sum(mark) * (low * self.under[2]).sum(mark)
        levels = [2 ** (BUCKET * k) for k in range(WINDOWS)[::-1]]
        drops = [a - b for a, b in zip(levels, [*levels[1:], 0])]
        return (
            depth,
            self.itself
            + (dot(old, drops) * self.before - (F.public(edge, drops) * ahead).sum(edge))
            * two(BUCKET - BUCKET * WINDOWS),
            lists,
        )

    def convolved(self, part, kind, n, w, sums):
        """Two sites, of which the first is the convolution's gate, and what the call reads."""
        on, name = {"x": self.X, "bc": self.BC}[part], "scan_" + part
        gate, other = self.table(name, ["scan_gate", kind], on)
        gate.equals(
            (self.recent * w[name + "_taps"] * (self.earlier(n.tensor) * w[name]).sum(self.D)).sum(self.tap, self.keys)
            + w[name + "_bias"]
        )
        return gate, other, {"sums": sums[part], "taps": w[name + "_taps"], "bias": w[name + "_bias"]} | self.listed

    def scan(self, n, w):
        """The update of the stream, and what the call that adds it reads."""
        F, heads, sides = self.F, self.heads, (self.which, self.group)
        sums = {
            name: self.sums(f"scan_{name}_sums", on).buffers["distances"]
            for name, on in (("x", self.X), ("bc", self.BC), ("step", heads))
        }
        [z] = self.table("scan_z", ["gate"], self.X, slots=0)
        z.equals((n.tensor * w["scan_z"]).sum(self.D))
        F.call(
            "scan_in",
            {},
            n.reads | {name: w["scan_" + name] for name in ("z", *sums)},
            z.roles("z_") | {name + "_sums": sums[name] for name in sums},
        )

        s, k, d = (self.bits(name, heads, name == "curves") for name in ("steps", "curves", "state"))
        marks = self.bits("marks", heads, 0, self.mark[-1], (self.edge, *self.mark[:-1]))
        log, margin = self.step(n, w, s)
        depth, windows, edges = self.walk(self.decay(log, k), d, marks)
        octave, piece = states(s, s.key), states(k, k.key_piece)
        F.rule(log + depth - spelled(UP, dot(octave, count(LEAST)), piece, k.key_r))
        up, down = curve(F, UP, k, "up", piece, k.key_r), curve(F, DOWN, k, "down", piece, k.key_r)
        lists = {
            name: F.buffer(f"{self.prefix}scan_{name}", "list", (self.T, heads)) for name in ("key", "query", "down")
        }
        F.call(
            "scan_steps",
            {},
            {"sums": sums["step"], "bias": self.word("scan_bias"), "rate": self.word("scan_rate")} | self.listed,
            margin.roles("margin_") | {"steps": s, "curves": k, "state": d, "marks": marks} | lists | edges,
        )

        gate, store, reads = self.convolved("x", "scan_x", n, w, sums)
        x, reads["key"] = self.stored(store, gate.value * up * two(UP_GRID)), lists["key"]
        F.call("scan_conv", {"part": "x"}, reads, gate.roles("gate_") | store.roles() | {"out": x})

        gate, whole, reads = self.convolved("bc", "scan_whole", n, w, sums)
        floors, counts, lists["floor"] = (
            self.bits("floors", sides, 1),
            self.bits("counts", sides, 0),
            F.buffer(self.prefix + "scan_floor", "list", (self.T, sides)),
        )
        floor, bc = states(floors, floors.floor), F.stored(whole.name, whole.size, whole.axes, 2)
        whole.equals(gate.value * dot(floor, map(two, count(-GRID, -1))))
        bc.role, whole.value = "cell", whole.size
        F.exact(whole.highest.sum(self.states) + floor[0] - 1 - counts.others)
        F.call(
            "scan_conv",
            {"part": "bc"},
            reads,
            gate.roles("gate_")
            | whole.roles()
            | {"out": bc, "floors": floors, "counts": counts, "floor": lists["floor"]},
        )

        y, [gated] = Sums(F, self.prefix + "scan_y", (self.T, self.X), "scan_sums"), self.table(
            "scan_g", ["scan_gated"], self.X
        )
        skip = self.word("scan_skip") * down * two(DOWN_GRID)
        folds = Folds(
            self,
            x,
            bc,
            d.u.sum() * two(QUERY_GRID),
            dot(octave, map(two, count())).sum() * two(LEAST),
            dot(floor, map(two, count(GRID))),
            windows,
            skip,
            lists,
        )
        g = self.stored(gated, z.value * folds.of(y), self.group)
        F.call(
            "scan_scan",
            {},
            {"x": x, "bc": bc, "skip": self.word("scan_skip")} | lists | z.roles("z_", "cells"),
            y.roles("y_") | gated.roles() | {"out": g},
        )

        normed = self.norm(
            "_scan", g, {"gain_scan": w["scan_gain"]}, self.readers["scan_g"], self.word("scan_numbers"), self.group
        )
        reads = {"scan_" + role: x for role, x in normed.reads.items()} | {"scan_weights": w["scan_out"]}
        return (normed.tensor * w["scan_out"]).sum(self.X), reads
