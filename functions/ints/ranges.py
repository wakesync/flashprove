# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof that committed weights fit their bits, that no line on a norm's output is too long or reads much of the strays, that
the heads of q and k keep their reach, and that the head's lines past the vocabulary are zero.
small.py plans it, with --ranges.
"""

import numpy as np

from functions.ints.rules import Llama
from functions.ints.settings import (
    CODES,
    GROUP,
    HEAD,
    bits_for,
    fine_head,
    finer_v,
    framed_head_cap,
    head_cap,
    inner_code,
    narrow_cut,
    plain_cap,
    unmultiplied,
)
from plan.function import axes
from plan.once import Once
from plan.tensors import flat, size

# By code: sums of multiples of its vectors across, each with the most for the mean square of its product with a line's bytes. The head's lines have LOOSER times that.
STRAIGHT = dict(TWO={(1,): 121}, THREE={(1,): 225}, FINE={(1,): 121}, FINEST={(1, 0): 12, (-5, 1): 20})
STRAIGHT, LOOSER = {CODES[name]: x for name, x in STRAIGHT.items()}, 4


class Ranges(Llama):
    def __init__(self, *args, **options):
        super().__init__(*args, **options | {"once": True})

    def schedule(self, layers):
        F, all_layers, self.once = self.F, self.settings["layers"], Once(self.F)
        norms = [self.settings["start"]] + [layer["outer"] for layer in all_layers]
        by_layer = [(self.weights(i), norms[i], all_layers[i]) for i in range(*layers or [len(all_layers)])]
        if not layers:
            ends = self.ends()
            by_layer += [(ends.embedding, None, None), (ends.head, norms[-1], None)]
            self.zero_from(ends.used, ends.head["lines"], ends.V[len(ends.head["lines"].rows) :])
        four = [128**3] * (not (self.OF_FRAMES or F.program.toy))  # Lean has four limbs.
        for weights, outer, layer in by_layer:
            with F.tag(next(iter(weights.values())).name.split("/")[0]):
                F.fetch(weights)
                F.wait(weights)
                for key, w in weights.items():
                    self.once.within(w, *(0, 1) if key == "unused" else (-self.weight_size(w), self.weight_size(w) - 1), *four)
                    code, norm, bound = self.code, outer, self.settings["sum" if layer else "logit"]
                    if key.endswith(("gate", "up")):
                        code, norm, bound = (
                            inner_code(layer),
                            layer["inner"],
                            layer["halves"][-key.startswith("routed_")].get("sum", bound),
                        )
                        bound = (
                            layer["halves"][-key.startswith("routed_")].get("gate_sum", bound)
                            if key.endswith("gate")
                            else bound
                        )
                    if key == "o" or key.endswith("down"):
                        if longest := (layer["o"] if key == "o" else layer["halves"][-key.startswith("routed_")]).get(
                            "column"
                        ):
                            self.once.room(longest**2 - (w * w).sum(self.D), longest**2)
                    if self.two in w.axes or self.three in w.axes:
                        gauged, cap = self.short(w, code, self.feature_axes(code), norm, bound)
                        if (
                            key.endswith(("gate", "up"))
                            and "spread" in (groups := layer["halves"][-key.startswith("routed_")]["groups"])[0]
                        ):
                            self.spread(w, code, gauged, cap, [group["spread"][key.endswith("up")] for group in groups])
                    elif key.endswith(("gate", "up")):
                        self.plain_lines(w, norm, bound, narrow_cut(code))
                    elif key == "v":
                        self.plain_lines(w, norm, bound << finer_v(layer))
                    self.state_lines(key, w, layer)
                    if w.name == "head/lines" and fine_head(self.settings):
                        self.fine_lines(ends, outer)
                    if key in ("q", "k") and "reach" in layer[key]:
                        self.reach(w, gauged, cap, unmultiplied(layer[key]), weights.get(f"first_{key}"))
        self.state_words(layers)
        self.once.prove()

    def state_words(self, layers):
        """Only a frame has any."""

    def state_lines(self, key, w, layer):
        """More about a matrix, in the wide frame."""

    def fine_lines(self, ends, norm):
        """An unused token's line is zero, and token 0 is used."""
        w, unused, cap = (
            ends.head["lines"],
            ends.head.get("unused", 0),
            head_cap(norm, self.shape["width"], self.settings["logit"]),
        )
        if "unused" in ends.head:
            cap = framed_head_cap(self.settings, self.ONES)
            self.F.rule(unused.at({ends.V: 0}))
            self.F.rule(self.F.public(ends.V, 1 * (np.arange(size(ends.V)) >= ends.used)) * unused)
        self.once.room(cap * (1 - unused) - (w * w).sum(self.D), cap)

    def zero_from(self, line, w, within):
        """A row of w holds its lines on the axes 'within'."""
        (row, rest), rows = divmod(line, size(within)), np.arange(size(w.rows))
        for on_rows, first in (rows == row, rest), (rows > row, 0):
            if on_rows.any():
                self.F.rule(
                    self.F.public(w.rows, 1 * on_rows)
                    * self.F.public(within, 1 * (np.arange(size(within)) >= first))
                    * w
                )

    def plain_lines(self, w, norm, bound, cut=0):
        cap = plain_cap(norm, self.shape["width"], bound, cut)
        self.once.room(cap - (w * w).sum(self.D), cap)

    def short(self, w, code, inputs, norm, bound):
        gauge = axes(**{f"gauge{code.features}": code.features})
        cap = code.cap(norm, self.shape["width"], bound, self.ONES * w.name.endswith(("gate", "up")))
        y = (self.F.public((gauge, inputs[0]), code.gauge) * w).sum(inputs[0])
        on = w.axes[: -len(inputs)], gauge, inputs[1:]
        y = self.once.stored(
            w,
            y,
            on,
            3,
            "ints_gauge",
            {"gauge": code.gauge.ravel().tolist(), "features": gauge.size, "length": size(inputs[1:])},
        )
        least = 128**5 * (not (self.OF_FRAMES or self.F.program.header["toy"]))  # Lean has six limbs.
        self.once.room(cap - (y * y).sum(gauge, inputs[1:]), max(cap, least))
        for times, most in STRAIGHT[code].items() if "limits" not in self.settings else ():
            most *= code.STRETCH**2 * int(size(inputs[1:])) * (LOOSER if w.name == "head/lines" else 1)
            across = sum(c * y.at({gauge: row}) for row, c in enumerate(times, code.inputs) if c)
            self.once.room(most - (across * across).sum(inputs[1:]), most)
        return y, cap

    def spread(self, w, code, y, cap, most):
        """The Gram matrix of each group of lines is small off its diagonal (Steps.together)."""
        lines = [axis for axis in w.axes if axis in flat(tuple(self.N.values()))]
        groups, rows = lines[:2], lines[2:]
        columns = flat(axes(**{f"column_{axis}": axis.size for axis in rows}))
        heads = [axis for axis in w.axes[: w.axes.index(groups[0])]] + groups
        on = (*heads, *rows, *columns)
        gram = (y * y.at({tuple(rows): columns})).sum([axis for axis in y.axes if axis not in on])
        gram = self.once.stored(
            w,
            gram,
            on,
            6,
            "ints_gram",
            {
                "gauge": code.gauge.ravel().tolist(),
                "features": code.features,
                "length": self.shape["width"] // code.inputs,
            },
        )
        off = self.F.public((rows, columns), 1 - np.eye(GROUP, dtype=int)) * gram
        self.once.room(
            self.F.public(groups, [(x * cap >> 4) ** 2 for x in most]) - (off * gram).sum(rows, columns),
            (max(most) * cap >> 4) ** 2,
        )

    def reach(self, w, y, cap, numbers, first):
        """reach^2 less a head's matrix (head_squares) has no negative eigenvalue: it is root root^T, plus a matrix of
        small entries, plus enough on the diagonal to outweigh these."""
        F, rows, times = self.F, (self.pair, *self.C), -(-self.sum**2 // cap)
        columns, inner = (flat(axes(**{f"{name}_{axis}": axis.size for axis in rows})) for name in ("column", "inner"))
        heads, bits = w.axes[: w.axes.index(self.pair)], bits_for(max(numbers["reach"]))
        on, outer = heads + rows + columns, lambda x: x * x.at({rows: columns})

        gram = outer(y).sum([axis for axis in y.axes if axis not in on])
        squares = outer(F.public((heads, rows), np.tile(np.reshape(numbers["scale"], (-1, HEAD // 2)), 2))) * (
            times * gram + (outer(first) if first else 0)
        )
        left = (
            F.public(heads, [x * x - (HEAD << bits + 4) for x in numbers["reach"]])
            * F.public((rows, columns), np.eye(HEAD, dtype=int))
            - squares
        )
        raised = F.buffer("root", "field", on)
        F.call("ints_root", {"bits": bits}, {"matrix": F.terms.evaluate(left, on)}, {"out": raised})
        root = self.once.number(raised, on, 2 << bits) - (1 << bits)
        self.once.within(left - outer(root.at({columns: inner})).sum(inner), -16 << bits, (16 << bits) - 1)
