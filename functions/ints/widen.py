# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a converted model (convert.py, families.py) into a wide frame (wide.py).

    python3 -m functions.ints.widen WEIGHTS FRAME FOLDER

writes its words into FOLDER, which the prover then takes as its weights. The large files stay where they are, and are
padded with zeros on their way to the cards. A frame that doesn't exist yet is made, with the sizes of SHAPE.
A tight frame gets only the wide vocabulary, which it needs beside a wide one.
"""

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

from functions.ends.rules import LINES, START, STOPS, VOCABULARY, WIDE_WORDS
from functions.ints import frame
from functions.ints.settings import (
    CARRY_SHIFT,
    GROUP,
    HEAD,
    ONES,
    SHELF,
    bits_for,
    fine_head,
    framed_head_cap,
    inner_code,
    stream_code,
    weight_digits,
)
from functions.ints.wide import FINER, LIFT, MeasuredWide, usual
from functions.ints.worst import Checked, find_lines, find_reach, hold_queries, make_room
from functions.padding import CONSTANT, ZERO, Filler, spare_from
from plan.program import ceil_div, round_up
from statement.turns import FINE, plain

SHAPE, LAYERS, CARDS = (
    dict(
        width=5376, queries=5, key_heads=8, dense=18432, neurons=18432, block=1024, experts=256, ranks=12, shelves=136
    ),
    48,
    8,
)
# The frame's limits are round numbers above those of the model from which it was made, and still hint at it.
LIMITS = {
    "scale/m": 40,
    "scale/over": 50,
    "first/score": 2**34 - 256,
    "first/heads/top": 35,
    "score": 2**31 - 256,
    "heads/top": 32,
    "heads/m": 19,
    "/reach": 2**27 - 256,
}
LOSER = 1 - 2 * LIFT  # a spare expert's bias
LONGER = 2  # A layer's last norm drops so many more bits, so that its input may fill seven digits.


def filled(items, n, spare):
    assert len(items) <= n, "the model is larger than the frame"
    return [*items, *[spare] * (n - len(items))]


def bounded(norm, finer=0):
    """With an epsilon at which m fits its planes."""
    target = norm["target"] << finer
    return norm | {
        "target": target,
        "shift": norm["shift"] + finer,
        "eps": max(norm["eps"], (target >> LIMITS["scale/m"]) ** 2),
    }


class Widened:
    def __init__(self, settings, shape=SHAPE, layers=LAYERS, cards=CARDS, words=WIDE_WORDS, router=None):
        self.small, self.own, self.shape, self.cards = settings, settings["shape"], shape, cards
        self.heads, self.own_heads = (x["queries"] * x["key_heads"] for x in (shape, self.own))
        self.router = router or next(layer["router"] for layer in settings["layers"] if layer["router"])

        # A card holds so many experts of a layer, so many blocks apart. Each line of the router has one, or -1.
        self.held, self.stride = ceil_div(self.own["experts"], cards), 1 << bits_for(
            ceil_div(self.own["neurons"], shape["block"]) - 1
        )
        self.lines = [
            e if i < self.held and (e := k * self.held + i) < self.own["experts"] else -1
            for k in range(cards)
            for i in range(shape["experts"] // cards)
        ]
        assert (
            self.stride <= SHELF and max(self.lines) == self.own["experts"] - 1 and self.own["width"] <= shape["width"]
        ), "the model is larger than the frame"

        last = settings["layers"][-1]
        level = (1 << CARRY_SHIFT - 1 + last["outer"]["shift"]) // last["outer"][
            "target"
        ]  # the gain that keeps the stream's unit
        eps = last["outer"]["eps"] * last["outer"]["gain"] ** 2 // level**2
        spare = last | {
            "router": None,
            "halves": last["halves"][:1],
            "keep": 1,
            "more": {"dense": 0},
            "outer": last["outer"] | {"eps": eps, "gain": level},
        }
        spare |= {name: last[name] | {"reach": [2**14]} for name in "qk"}  # It has no lines.
        self.layers = filled(settings["layers"], layers, spare)
        self.settings = settings | {
            "shape": shape,
            "words": words,
            "start": bounded(settings["start"]),
            "layers": [self.layer(i, layer) for i, layer in enumerate(self.layers)],
        }

    def first_block(self, i):
        """Where a layer's experts begin in each card's pool."""
        return (i % 2 and bool(self.layers[i - 1]["router"])) * self.held * self.stride

    def layer(self, i, layer):
        theta, amplitude = (self.small["rotary"][key] for key in ("theta", "amplitude"))
        more = (
            {"amplitude": amplitude, "frequencies": [x / 2**FINE for x in plain(theta)] * 2}
            if layer["rotary"]
            else {}
        )
        more |= layer.get("more", {})
        more["norms"] = (
            usual(self.shape)["norms"] | {"o": {"eps": 0, "target": layer["o"]["weight"]}} | more.get("norms", {})
        )
        if self.own_heads == self.heads:
            more["key_heads"] = self.own["key_heads"]
        heads = {name: self.head_numbers(layer[name], name, more["norms"]) for name in "qk"}
        o = layer["o"] | {"scale": filled(layer["o"]["scale"], self.heads, 1 << layer["o"]["shift"])}
        norms = {"inner": bounded(layer["inner"], FINER), "outer": bounded(layer["outer"], LONGER)}
        return (
            layer
            | heads
            | norms
            | {"rotary": True, "o": o, "router": self.router, "halves": [self.neurons(i, layer, more)], "more": more}
        )

    def head_numbers(self, numbers, name, norms):
        def by_head(x, each, spare):
            return filled(np.resize(np.array(x, object), self.own_heads * each).tolist(), self.heads * each, spare)

        if "weights" in norms[name]:
            norms[name] = norms[name] | {"weights": by_head(norms[name]["weights"], HEAD, 0)}
        else:
            norms[name] = {"eps": 0, "target": 1 << FINER}
        reach = {"reach": by_head(numbers["reach"], 1, numbers["reach"][0])} if "reach" in numbers else {}
        return numbers | reach | {"scale": by_head(numbers["scale"], HEAD // 2, 0), "shift": numbers["shift"] + FINER}

    def neurons(self, i, layer, more):
        """The dense neurons come first, and then those of each chosen expert."""
        block, halves, groups, runs = (
            self.shape["block"],
            layer["halves"][:1] + layer["halves"][1:] * more.get("chosen", 1),
            [],
            [],
        )
        for half in halves:
            count = len(half["groups"])
            runs.append({"first": GROUP * len(groups), "count": GROUP * count})
            own = [{"groups": group, "counts": half["weight"]} for group in half["groups"]]
            spare, own[-1] = own[0], own[-1] | {"counts": half["weight"] * half.get("loud", 1)}
            silent = {"groups": frame.blank(layer)["halves"][0]["groups"][0], "counts": own[-1]["counts"]}
            groups += filled(own, round_up(count, block // GROUP), silent)
        groups = filled(groups, self.shape["neurons"] // GROUP, spare)
        more.setdefault("dense", runs[0]["count"])
        if layer["router"]:
            room = SHELF * self.shape["shelves"] // self.cards
            assert self.first_block(i) + self.held * self.stride < room, "the model's experts don't fit the pool"
            addresses = [
                max(e, 0) // self.held * room + self.first_block(i) + max(e, 0) % self.held * self.stride
                for e in self.lines
            ]
            more["runs"] = [run | {"rank": rank, "addresses": addresses} for rank, run in enumerate(runs[1:])]
            for key, spare in ("bias", LOSER), ("bonus", 0):
                more[key] = [more.get(key, [0] * (e + 1))[e] if e >= 0 else spare for e in self.lines]
        return halves[0] | {key: [group[key] for group in groups] for key in groups[0]} | {"weight": 1, "loud": 1}

    def frame(self, positions=1024):
        public = frame.make(self.settings, positions=positions, kind=MeasuredWide)
        return public | {
            "limits": {
                name: next((x for end, x in LIMITS.items() if name.endswith(end)), n)
                for name, n in public["limits"].items()
            }
        }

    # The files

    def make_room(self, weights, limits, positions):
        before, layers = self.settings["start"], self.settings["layers"]

        def measure(i):
            find_lines(layers[i], self.shape, self.small, self.small["layers"][i], weights / f"layer{i}")
            find_reach(layers[i], self.settings, self.small, weights / f"layer{i}")

        list(ThreadPoolExecutor(8).map(measure, range(len(self.small["layers"]))))
        for pair in zip(layers[::2], layers[1::2]):  # They share a pool.
            for layer in pair:
                lines = layer["more"].setdefault("lines", usual(self.shape)["lines"])
                lines["routed_down"] = max(other["more"].get("lines", lines)["routed_down"] for other in pair)
        for i, layer in enumerate(layers[: len(self.small["layers"])]):
            if len(over := hold_queries(layer, limits["routed/score" if i else "first/score"], positions)):
                print(
                    f"layer {i} holds the queries of {len(over)} heads, which were up to {over.max():.1f} times too long"
                )
            if steps := make_room(before, layer, self.shape, self.settings["sum"]):
                print(f"layer {i} needed", *sorted(steps))
            before = layer["outer"] = bounded(layer["outer"])

    def check_head(self, weights):
        lines = zip(*np.memmap(weights / "head/lines", np.int8, "r").reshape(2, -1, self.own["width"]))
        assert max(np.square(low + 256.0 * high).sum() for low, high in lines) <= framed_head_cap(
            self.settings, ONES
        ), "a line of the head is too long"

    def pad_layer(self, filler, i, layer):
        (width, room), keys = (x["width"] for x in (self.own, self.shape)), self.own["key_heads"]
        lines, features, neurons = (
            HEAD * stream_code(self.small).features,
            inner_code(layer).features,
            GROUP * len(layer["halves"][0]["groups"]),
        )
        repeats = filled([n % keys for n in range(self.own_heads)], self.heads, -1)
        sizes = {
            "q": ((self.own_heads, lines, width), (self.heads, lines, room)),
            "k v": ((keys, lines, width), (repeats, lines, room)),
            "first_k first_v": ((keys, 1, HEAD), (repeats, 1, HEAD)),
            "o second_o": ((width, self.own_heads * HEAD), (room, self.heads * HEAD)),
            "gate up": ((neurons * features, width), (self.shape["neurons"] * features, room)),
            "down second_down": ((width, neurons), (room, self.shape["neurons"])),
            "router": ((self.own["experts"], 1, width), (self.lines, 1, room)),
        }
        for names, (own, padded) in sizes.items():
            for key in names.split():
                name, digits = f"layer{i}/{key}", weight_digits(key, self.small, layer)
                filler.pad(
                    name,
                    name if i < len(self.small["layers"]) and (filler.weights / name).exists() else None,
                    (digits, *own),
                    (digits, *padded),
                )

    def pad_pool(self, filler, i):
        """One layer's experts are shelves as they are, if they have a shelf's size. Any others are written again."""
        (width, room), shelf, features = (
            (x["width"] for x in (self.own, self.shape)),
            SHELF * self.shape["block"],
            inner_code(self.layers[i]).features,
        )
        routed = [j for j in range(i, len(self.layers))[:2] if self.layers[j]["router"]]
        shelves = ceil_div(len(routed) * self.held * self.stride, SHELF)
        for key in "routed_gate", "routed_up", "routed_down":
            start, source = (
                weight_digits(key, self.small, self.layers[i]),
                self.cards,
            ), routed and f"layer{routed[0]}/{key}"
            if routed and (routed[1:] or self.own["neurons"] != shelf or self.own["experts"] % self.cards):
                self.shelved(filler, key, routed, start[0], shelves).tofile(
                    source := filler.path(f"layer{i}/narrow/{key}")
                )
            sizes = [
                (n, d, shelf) if key == "routed_down" else (n * shelf * features, d)
                for n, d in ((shelves, width), (self.shape["shelves"] // self.cards, room))
            ]
            filler.pad(f"layer{i}/{key}", source or None, *((*start, *x) for x in sizes))

    def shelved(self, filler, key, routed, digits, shelves):
        block, neurons, down = self.shape["block"], self.own["neurons"], key == "routed_down"
        length = self.own["width"] * (1 if down else inner_code(self.layers[routed[0]]).features)
        pool = np.zeros((digits, self.cards, shelves * SHELF * block, length), np.int8)
        for i in routed:
            experts = np.fromfile(filler.weights / f"layer{i}/{key}", np.int8).reshape(
                digits, -1, *(neurons, length)[:: -1 if down else 1]
            )
            for e, w in enumerate(experts.swapaxes(0, 1)):
                first = (self.first_block(i) + e % self.held * self.stride) * block
                pool[:, e // self.held, first : first + neurons] = w.mT if down else w
        return np.ascontiguousarray(pool.reshape(digits, -1, SHELF * block, length).mT) if down else pool

    def label_padding(self, filler, m, i, layer):
        keys, block, more = self.own["key_heads"] * HEAD, self.shape["block"], layer["more"]
        heads = filled([n % keys for n in range(self.own_heads * HEAD)], self.heads * HEAD, ZERO)
        filler.alike(m.F, f"layer{i}/(keys|k/sum|k|v)", m.K, heads)
        used = round_up(max([more["dense"]] + [run["first"] + run["count"] for run in more.get("runs", ())]), block)
        for names, label in ("neurons|u|h", ZERO), ("a|b|s", CONSTANT):
            filler.alike(m.F, f"layer{i}/({names})", m.N["neurons"], spare_from(used, self.shape["neurons"], label))
        for name in f"layer{i}/second_o", f"layer{i}/second_down":
            if not (filler.weights / name).exists():
                filler.alike(m.F, name + "/sums", (), ZERO)

    def fill(self, public, weights, folder, positions=1024):
        filler = Filler(weights, folder)
        self.check_head(filler.weights)
        self.make_room(filler.weights, public["limits"], positions)
        for i, layer in enumerate(self.layers):
            self.pad_layer(filler, i, layer)
        for i in range(0, len(self.layers), 2):
            self.pad_pool(filler, i)
        function = MeasuredWide(self.settings, public["limits"], 1, 1, positions, plan=False)
        Checked(function)
        for i, layer in enumerate(self.settings["layers"][: len(self.small["layers"])]):
            self.label_padding(filler, function, i, layer)
        pad_ends(filler, self.small, public)
        frame.fill(self.settings, public, filler.folder, positions, MeasuredWide, filler.private)


def pad_ends(filler, settings, public):
    own = {"lines": LINES, "vocabulary": VOCABULARY, "stops": STOPS, "start": START} | settings.get("words", {})
    widths = settings["shape"]["width"], public["shape"]["width"]
    filler.ends(public["words"], *widths, *own.values(), 1 if fine_head(settings) else stream_code(settings).features)
    filler.safeguard(filled(range(len(settings["layers"])), len(public["layers"]), -1), *widths)


def fill_tight(settings, public, weights, folder, positions=1024, words=WIDE_WORDS):
    filler = Filler(weights, folder)
    for file in filter(Path.is_file, filler.weights.glob("layer*/*")):
        filler.path(file.relative_to(filler.weights)).symlink_to(file)
    pad_ends(filler, settings, public := public | {"words": words})
    frame.fill(settings | {"words": words}, public, filler.folder, positions, private=filler.private)


def main(weights, name, folder):
    settings = json.loads(Path(weights, "settings.json").read_text())
    if not (frame.FRAMES / f"{name}.json").exists():
        frame.save(Widened(settings).frame(), name)
    if "block" not in (public := frame.listed(name))["shape"]:
        return fill_tight(settings, public, weights, folder)
    Widened(settings, public["shape"], len(public["layers"]), router=public["layers"][0]["router"]).fill(
        public, weights, folder
    )


if __name__ == "__main__":
    main(*sys.argv[1:])
