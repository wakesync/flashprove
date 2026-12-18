# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A Mamba block's rules, but for its scan. See FUNCTION.md."""

from types import SimpleNamespace

import numpy as np

from functions.super.format import *
from functions.super.gadgets import Divide, Shift
from functions.super.recipes import split
from functions.super.steps import Scanning
from plan.function import axes
from plan.tensors import size


class Mamba(Scanning):
    def mamba_axes(self):
        """Returns the axes of the block's weights."""
        c, D, W = self.config, self.D, self.W
        self.tap, self.group, self.side = axes(tap=TAPS, group=c["groups"], side=2)
        self.heads = self.group, *split("head", c["heads"] // c["groups"], 2, 2)
        self.channels, self.states = split("channel", CHANNELS, 32), split("state", STATES, 2, 32)
        self.recent = self.looking_back(np.arange(TAPS)[::-1, None], self.tap)
        X, BC = (self.heads, self.channels), (self.group, self.side, self.states)
        both = dict(
            x=(X, W),
            x_taps=(X, self.tap),
            x_bias=X,
            bc=(BC, W),
            bc_taps=(BC, self.tap),
            bc_bias=BC,
            z=(X, W),
            z_scale=X,
            **self.scan_axes(),
        )
        return {kind: both | {LAST[kind]: (D, X)} for kind in ENDS}

    def mamba(self, stream, w):
        F, channels, sides = self.F, (self.heads, self.channels), (self.group, self.side)
        x, bc = self.convolved(stream, w, self.noted_sums(stream, w, "x", channels)), SimpleNamespace()

        sums = self.noted_sums(stream, w, "bc", (sides, self.states))
        with self.calling(
            "conv",
            "bc",
            args={"curve": "bc"} | self.far,
            late=True,
            sums=sums,
            taps=w["bc_taps"],
            bias=w["bc_bias"],
            **self.listed,
        ):
            t = self.wide("table", (sides, self.states), {"silu": SILUS["bc"], "shifted": Shift(STATE_SHIFT)})
            full = t.silu(self.conv(stream, w, "bc"))
            bc.exponent, factor = self.words("words", sides, SHORTER)(
                F.public(self.side, [4**C_FINER, 1]) * (full * full).sum(self.states)
            )
            bc.value = t.shifted("shifted", full * factor, STATE_LENGTH.bit_length() + C_FINER)
            bc.note, bc.exponents = F.note("note", bc.value.axes, bc.value, bits=15), F.note(
                "exponents", self.word_axes(sides), bc.exponent
            )
        first = {"scan/states": (F.card, sides, self.states)}
        bc.value.follows, full.follows = first | {"scan/keys": (self.T, self.group)}, first | {
            full.name: (self.T, sides)
        }

        F.derived.add(x.value)
        return self.gated(stream, w, self.scan(stream, w, x, bc), self.noted_sums(stream, w, "z", channels))

    def gated(self, stream, w, scanned, z):
        F, channels, gate, end, most_y = (
            self.F,
            (self.heads, self.channels),
            CURVES_OF[self.kind][1],
            ENDS[self.kind],
            MOST_Y[self.kind],
        )
        reads = {"y": scanned.y, "z": z, "scale": w["z_scale"]}
        args, cut = {"curve": gate} | self.far, Y_CUT + self.finer
        with self.calling("gate", args=args, late=True, gain=scanned.noted_gain, rest=scanned.rest, **reads):
            t = self.wide("table", channels, {"rest": cut, "silu": SILUS[gate], "shifted": Shift(end.cut)})
            t.table.one_point = True
            t.lay(lambda a: {"rest": a}, scanned.rest)
            y = F.stored(f"{F.scope}/y", (scanned.value + (2**cut // 2 - t.rest)) / 2**cut, t.table.axes, 5)
            y.array = scanned.y.array
            t.whole(y, most_y.bit_length())
            F.known(y, most_y)  # by the scan's total and the skip's planes
            gated = t.store("sums", y * t.silu(self.times(stream.features, w, "z")), GATED)
            squares = F.store("squares", (gated * gated).sum(self.channels), (self.T, self.heads), 2 * GATED + 6)
            multiplier = self.multiplier(squares, scanned.gain, end)
            F.known(
                o := t.shifted("normed", gated * multiplier, end.bits | 7), 2 ** (end.bits | 7)
            )  # by its row's length
            note, reads["multiplier"] = F.note("note", o.axes, o, bits=end.bits | 7), self.long_note(
                "multiplier", multiplier
            )
        stores = "slope", "lever", "silu", "sums", "normed"
        F.apart(
            ("lengths", "length", "root", "factor", "multipliers", "multiplier", "table", *stores),
            squares=squares,
            gain=scanned.noted_gain,
        )
        F.apart(("table", *stores), rest=scanned.rest, **reads)
        F.apart(stores, **reads)  # Root A needs none of these.
        for a, host in (o, o), (y, y), (F.writes["silu"], y):
            a.follows = {host.name: (F.card, channels)}
        self.gate_folds(t.table, reads, gated, gate)
        F.derived |= {F.writes["silu"], gated, o}
        return self.add(w, {LAST[self.kind]: note}, **{LAST[self.kind]: o})

    def convolved(self, stream, w, sums):
        curve = CURVES_OF[self.kind][0]
        with self.calling(
            "conv",
            "x",
            args={"curve": curve} | self.far,
            late=True,
            sums=sums,
            taps=w["x_taps"],
            bias=w["x_bias"],
            **self.listed,
        ):
            value = self.wide("table", (self.heads, self.channels), SILUS[curve])(self.conv(stream, w, "x"))
            return SimpleNamespace(value=value, note=self.F.note("note", value.axes, value, bits=23))

    def group_epsilon(self):
        return (CHANNELS * size(self.heads[1:]) << 2 * LENGTH_UNIT) // self.config.get("epsilon", EPSILON)

    def gate_folds(self, table, reads, gated, curve):
        """The forms that silu and normed add to their products fold from z and the sums, not from the planes."""
        F, reads = self.F, {key: reads[key] for key in ("z", "scale", "multiplier")} | {"sums": gated, "table": table}
        forms = {
            role: next(term.factors[0][0] for term in F.writes[role].definition.terms if len(term.factors) == 1)
            for role in ("silu", "normed")
        }

        def fold(roles, far=self.far):
            for role, (weights, out) in roles.items():
                args = {
                    "curve": curve,
                    "of": role,
                    "c0": forms[role].c0,
                    "coefs": [forms[role].coefs.get(i, 0) for i in range(table.width)],
                }
                F.program.call("super_gate_fold", args | far, F.arrays(reads) | {"weights": weights}, {"out": out})

        table.fold_by(fold, forms)

    def multiplier(self, squares, gain, end):
        """For each head, its gain over the length of its group."""
        t = self.words("lengths", self.heads, {"root": HEAD_ROOT}, hashed=False)
        holder = self.words("length", self.heads, {"length": HEAD_ROOT.bits + GAIN_BITS})
        length = holder.hold("length", t.root(squares) * gain + 2**end.length_cut // 2)[end.length_cut :]
        root, divide = self.words("root", self.group, GROUP_ROOT), self.words(
            "factor", self.group, Divide(INVERSE_BITS, GROUP_ROOT.bits)
        )
        factor = divide(end.root << INVERSE - 8, root((length * length).sum(self.heads[1:]) + self.group_epsilon()))
        t = self.words("multipliers", self.heads, {"value": INVERSE_BITS + GAIN_BITS}, hashed=False)
        return (
            t.hold("value", factor * gain)[INVERSE + end.length_cut + HEAD_ROOT.cut - end.bits - end.cut :] + end.plus
        )

    def noted_sums(self, stream, w, key, lines):
        with self.calling("sums", key + "_sums", features=stream.features, lines=w[key]):
            return self.F.note("sums", (self.T, lines), (stream.features * w[key]).sum(self.W), bits=23)

    def conv(self, stream, w, key):
        sums = self.times(self.earlier(stream.features), w, key)
        return (self.recent * w[key + "_taps"] * sums).sum(self.tap, self.keys) + self.conv_bias(w, key)

    def conv_bias(self, w, key):
        return 2**CONV_BIAS * w[key + "_bias"]
