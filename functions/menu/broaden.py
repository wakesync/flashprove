# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Gives a converted model (functions/ints/convert.py, families.py) the form of the family "wide", at its own sizes."""

from functions.ints import frame
from functions.ints.settings import GROUP, HEAD, inner_code, stream_code, weight_digits
from functions.ints.widen import Widened, filled
from functions.ints.wide import usual
from functions.menu.broad import ANGLES
from plan.program import ceil_div, round_up


class Broadened(Widened):
    def __init__(self, settings, c, router):
        own, cards, ranks = settings["shape"], c["cards"], c["rooms"]["ranks"]
        most = max(
            round_up(GROUP * len(x["halves"][0]["groups"]), own["neurons"])
            + own["neurons"] * x.get("more", {}).get("chosen", 1)
            for x in settings["layers"]
        )
        shape = dict(
            width=round_up(own["width"], c["channels"]),
            queries=1,
            key_heads=round_up(own["queries"] * own["key_heads"], 4),
            dense=most,
            neurons=most,
            block=own["neurons"],
            experts=round_up(max(own["experts"], ranks), cards),
            ranks=ranks,
            shelves=2**14,
        )
        self.columns = c.get("columns", c["rooms"]["dense"]) // GROUP
        super().__init__(settings, shape, len(settings["layers"]), cards, settings.get("words", {}), router)

    def first_block(self, i):
        return 0

    def groups(self, layer):
        """Its dense groups, and as many as fill parts of equal size."""
        n = len(layer["halves"][0]["groups"])
        return n, round_up(n, ceil_div(n, self.columns))

    def parted(self, weights):
        """The settings, with a layer's neurons in two halves again."""
        angles, layers = [], []
        for i, (layer, own) in enumerate(zip(self.settings["layers"], self.small["layers"])):
            (half,), more = layer["halves"], usual(self.shape) | layer["more"]
            runs = [(0, len(own["halves"][0]["groups"]))] + [
                (run["first"] // GROUP, run["count"] // GROUP) for run in more.pop("runs")[:1]
            ]
            halves = [half | {key: half[key][first : first + n] for key in ("groups", "counts")} for first, n in runs]
            for key, silent in ("groups", frame.blank(own)["halves"][0]["groups"][0]), (
                "counts",
                halves[0]["counts"][-1],
            ):
                halves[0][key] = filled(halves[0][key], self.groups(own)[1], silent)
            turn = [more.pop("amplitude"), more.pop("frequencies")]
            angles += [turn] * (turn not in angles and turn[0] > 1)
            more |= {
                "angles": angles.index(turn) if turn in angles else -1,
                "second": {key: (weights / f"layer{i}/second_{key}").exists() for key in ("o", "down")},
            }
            layers.append(layer | {"router": own["router"], "halves": halves, "more": more})
        assert len(angles) <= ANGLES, "the model's layers turn in too many ways"
        return self.settings | {
            "shape": self.shape | {"neurons": self.own["neurons"]},
            "angles": angles,
            "layers": layers,
        }

    def pad(self, filler):
        (width, room), keys, n = (
            (x["width"] for x in (self.own, self.shape)),
            self.own["key_heads"],
            self.own["neurons"],
        )
        repeats = filled([h % keys for h in range(self.own_heads)], self.heads, -1)
        for i, layer in enumerate(self.small["layers"]):
            lines, features, neurons = (
                HEAD * stream_code(self.small).features,
                inner_code(layer).features,
                [GROUP * x for x in self.groups(layer)],
            )
            experts = self.own["experts"], self.lines
            sizes = {
                "q": ((self.own_heads, lines, width), (self.heads, lines, room)),
                "k v": ((keys, lines, width), (repeats, lines, room)),
                "first_k first_v": ((keys, 1, HEAD), (repeats, 1, HEAD)),
                "o second_o": ((width, self.own_heads * HEAD), (room, self.heads * HEAD)),
                "gate up": ((x * features, y) for x, y in zip(neurons, (width, room))),
                "down second_down": zip((width, room), neurons),
                "router": ((x, 1, y) for x, y in zip(experts, (width, room))),
                "routed_gate routed_up": ((x, n * features, y) for x, y in zip(experts, (width, room))),
                "routed_down": ((x, y, n) for x, y in zip(experts, (width, room))),
            }
            for names, (own, padded) in sizes.items():
                for key in names.split():
                    source, digits = (filler.weights / f"layer{i}/{key}").exists() and f"layer{i}/{key}", weight_digits(
                        key, self.small, layer
                    )
                    if source or key in ("o", "down"):  # These may be zeros.
                        filler.pad(f"layer{i}/wide/{key}", source or None, (digits, *own), (digits, *padded))
