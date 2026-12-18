# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""F's tables, rules and schedule (FUNCTION.md). Every width follows from a bound that holds for all weights.

small.py has the schedule of real proofs. With 'layers' only these are proved, from a hashed stream that the
prover makes of the file input (two digits on card, slot, position and channel).
"""

import json
import re
from itertools import islice
from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ends.layout import Layout, tiles, with_rows
from functions.ends.limits import halving, too_coarse
from functions.ends.rules import START, VOCABULARY, Ends, largest_divisor
from functions.ints.settings import (
    CARRY_BITS,
    CARRY_SHIFT,
    GATE_SCALES,
    GROUP,
    HEAD,
    LIMITS,
    SPLIT,
    Steps,
    bits_for,
    check_settings,
    curve_planes,
    curve_range,
    curve_value,
    digits_for,
    fine_head,
    finer_v,
    has_own_sums,
    holds,
    inner_code,
    is_narrow,
    logit_bits,
    long_line,
    narrow_cut,
    place_cells,
    place_curve,
    reach_room,
    rotary_table,
    stream_code,
    unmultiplied,
    weight_bits,
    weight_digits,
)
from functions.versions import rules
from plan.function import Function, axes
from plan.tensors import Virtual, flat, size, tensor
from plan.named import tagged as digest

ROWS, LONGEST_ROW = 256, 5_242_880  # The most in a table's place, and in a row of the weights' commitment.
SCORE_BITS = 39  # The pass holds a score in five bytes.
TURNS = 8192  # The longest text. All plans of a model are made for it, so that its weights have one ID.
ALIGN = 8  # Places are read faster if they fill whole sectors of 32 bytes.


def split(name, n, *limits):
    """Axes that multiply to n. All but the first are as large as their limits allow."""
    parts = []
    for limit in reversed(limits):
        parts.insert(0, largest_divisor(n, limit))
        n //= parts[0]
    return flat(axes(**{f"{name}{i}": part for i, part in enumerate([n, *parts])}))


def clamp_rules(t, top, bits, unsigned=False):
    """Returns the excess as a signed number. Without a sign of its own, it is laid less 1 under a top bit of 0."""
    n = len(t.fields["excess"])
    if bits < 3 and not unsigned:
        t.limits.append(too_coarse)
    if n - (not unsigned) >= bits:
        t.limits.append(
            lambda *at: halving(
                t,
                [t.excess[i] for i in range(n - (not unsigned))],
                1 - top[bits - 1] if unsigned else t.excess[-1],
                bits,
                *at,
            )
        )
    if unsigned:
        up = top[bits - 1]
        if bits > 1:
            t.never(sum(t.excess[i] + up - 1 for i in range(n)), sum(up - top[i] for i in range(bits - 1)))
        return t.excess - ((1 << n) - 1) * (1 - up)
    sign, full = t.excess[-1], (1 << bits) - 1
    t.never(sign, top)
    t.never(t.excess[:-1], full - top - full * sign)
    return t.excess - (1 << n) * sign


def excess_planes(bound, bits, top, unsigned=False):
    """For numbers within this bound of the box's middle."""
    return bits_for(max((bound >> bits - top) + 1 - (1 << top - 1), 1)) + (not unsigned)


def curve_rules(t, curve):
    """Returns the argument, and the values under the curve's forms."""
    t.never(t.above, t.below)
    for flag, field in (t.above, "over"), (t.below, "under"):
        if t.fields[field]:
            t.never(1 - flag, getattr(t, field))
    gates, forms = ([t.form(dict(enumerate(form[1:])), form[0]) for form in curve[key]] for key in ("gates", "forms"))
    for i, gate in enumerate(gates):
        t.bit(gate - 2 * t.gates[i])
    return t.low + (1 << curve["fields"]["low"]) * (t.above + t.over - t.below - t.under) - curve["offset"], forms


def cell_rules(t, curve):
    """Returns the argument, and the values under the curve's forms."""
    cell, pins, code = curve["cell"], curve["pins"], [t.code[i] for i in range(len(curve["lengths"]))]
    others = code + [t.gap[cell + i] for i in range(pins)]
    t.never(
        *(
            f
            for other, row in zip(others, curve["rule"])
            if any(row)
            for f in (other, sum(c * y for c, y in zip(row, code)))
        )
    )
    if cell + pins < curve["fields"]["gap"]:
        t.never(sum(code), t.gap[cell + pins :])
    t.never(
        t.top,
        (1 << cell) - 1 - t.gap[:cell] + sum(1 - y if curve["units"][0][0] >> i & 1 else y for i, y in enumerate(code)),
    )
    argument = (
        t.gap + 1 + (1 << cell) * (len(curve["units"]) - t.top - sum(c * y for c, y in zip(curve["lengths"], code)))
    )
    t.never(t.top, argument)  # This follows from the others, and spells out what the mark means.
    gates, forms = ([t.form(dict(enumerate(form[1:])), form[0]) for form in curve[key]] for key in ("gates", "forms"))
    for i, gate in enumerate(gates):
        t.bit(gate - 2 * t.gates[i])
    return argument, forms


def steps_rules(t, stages):
    """Unless a stage is full, the next one is empty and less than a step is left. Both factors have the integer's sign."""
    planes, left = iter(t.fields["steps"]), t.fields["left"]
    own, ends = [list(islice(planes, bits)) for bits, _ in stages], [step for _, step in stages] + [len(left)]
    assert ends == sorted(ends)
    for stage, after, first, end in zip(own, own[1:] + [[]], ends, ends[1:]):
        t.never(
            sum(t.number([i]) - t.sign for i in (*after, *left[first:end])),
            sum(1 - t.sign - t.number([i]) for i in stage),
        )


def floor_fields(numerator, least, most):
    return {"m": bits_for(numerator // least), "rest": bits_for(most), "room": bits_for(most)}


class Llama:
    RULES = ("ints",)
    ROWS = ROWS
    MOST_POSITIONS = 8191  # without turns
    LONG = False  # whether it takes the settings of long requests
    LIMITS = LIMITS
    OF_FRAMES = ()  # the settings that it takes, of those that only frames have
    FINER = 0  # The wide frame's factors make q and k so many bits longer than their reach.
    ONES = 0  # Its last channels read as this.
    READ_ONCE = ()  # The ends of the names of weights that only the one-time proof reads.
    ENDS = Ends
    most_keys = 0

    def __init__(
        self,
        settings,
        cards,
        slots,
        positions,
        layers=None,
        packed=False,
        safeguard=None,
        toy=False,
        rows=None,
        nested=False,
        turns=0,
        **options,
    ):
        check_settings(settings, limits=self.LIMITS)
        if foreign := {*settings, *settings["shape"], *settings.get("words", ())} & {
            "limits",
            "framed",
            "block",
            "shelves",
            "ranks",
        } - {*self.OF_FRAMES}:
            raise ValueError(f"only frames have the settings {sorted(foreign)}")
        if "frame" in settings or {*settings, *settings["layers"][0]} & {"seam", "far", "group", "score"}:
            raise ValueError("these settings aren't for this function")
        if self.LONG and ("limits" in settings or has_own_sums(settings)):
            raise ValueError("long requests have no frame, and one bound for all sums")
        turns = turns if self.LONG else settings.get("chunk", turns)
        if turns and (self.LONG or self.OF_FRAMES or turns > TURNS):
            raise ValueError(f"only short requests without a frame have turns, and at most {TURNS}")
        if positions > (most := turns or self.MOST_POSITIONS):
            raise ValueError(f"F has at most {most} positions")
        if "chunk" in settings:
            chunk, joins = settings["chunk"], [layer.get("join") for layer in settings["layers"]]
            keys, *others = {(join or {}).get("keys", chunk) for join in joins}
            rotary = [layer["rotary"] and keys == chunk for layer in settings["layers"]]
            if others or chunk % keys or keys & keys - 1 or rotary != [not join for join in joins]:
                raise ValueError("just the layers that see several segments join them, and these have one size, a power of two")
        self.settings, self.shape, self.sum = settings, settings["shape"], settings["sum"]
        self.rotary = np.array(rotary_table(settings["rotary"], settings.get("chunk", most)), "<i8")
        self.cos, self.sin = self.rotary.take(range(positions), 1, mode="wrap")
        self.turned, self.most_keys = turns, TURNS if turns > 1024 else turns  # Bounds and widths hold for so many, if it is set.
        config = self.shape | {
            "cards": cards,
            "slots": slots,
            "positions": positions,
            "rows": rows or 0,
            "cos": self.cos.ravel().tolist(),
            "sin": self.sin.ravel().tolist(),
        } | ({"turns": turns} if turns else {})
        self.F = Function("ints", cards, toy, with_rows(config), **options)
        self.layouts, self.safeguard = {}, safeguard is not None and safeguard | {"layers": len(settings["layers"])}
        self.F.weight_size = self.weight_size
        self.make_axes(slots, positions)
        if packed or rows or nested:
            self.share_slots(nested)
        if (
            self.shape["width"] % 2
            or positions % 32
            or self.shape["experts"] % cards
            and any(layer["router"] for layer in settings["layers"])
        ):
            raise ValueError("the width, the positions or the experts don't divide")
        self.schedule(layers)
        if not (layers or options.get("once")) and (
            unread := [w for w in self.F.unread() if not w.name.endswith(self.READ_ONCE)]
        ):
            raise ValueError(f"no rule reads {unread}")

    def named(self):
        """The function, with the digest of its settings."""
        from functions.ints.as_text import constants

        own = self.settings | {"words": self.settings.get("words", {}) | {"start": None}}  # It belongs to the constraints.
        file = constants(json.dumps(own), self.settings.get("chunk", self.turned))
        self.F.program.header["model"] = f"ints, settings {digest(file)}" + rules(
            self.F, *self.RULES, *["joined"] * ("chunk" in self.settings)
        )
        return self.F

    def schedule(self, layers):
        F, settings, self.name = self.F, self.settings, "start"
        if layers:
            given = F.buffer("input", "int", (self.T, self.D), digits=weight_digits("embedding", settings))
            for step in "fetch", "await":
                F.call(step, {"file": "input"}, writes={"out": given})
        else:
            ends = self.ends()
            given = ends.embed()
        numbers = range(*layers or [len(settings["layers"])])
        weights = [self.weights(i) for i in numbers] + ([] if layers else [ends.head])
        self.fetch(weights[0], "attention", "plain", "routed")
        stream = self.outer_norm(
            given, self.length(1 << weight_bits("embedding", settings, {}) - 1), settings["start"], free=bool(layers)
        )
        guard = not layers and ends.safeguard
        self.hash_stream(stream, guard)
        # What the first two ticks of a layer close for the layer before.
        left = SimpleNamespace(
            tables=[] if layers else [stream.table], hashed=[], weights=[] if layers else [ends.embedding]
        )

        for i, w, ahead in zip(numbers, weights, weights[1:] + [{}]):
            self.name, layer = f"layer{i}", settings["layers"][i]
            with F.tag(self.name):
                self.fetch(ahead, "attention", "plain")
                F.wait(*self.stage(w, "attention"))
                heads = self.project(stream, w, layer)
                o = self.attend(heads, layer)
                self.tick(1, o.table, *left.tables)
                self.tick(2, o.scores, *left.hashed, open=left.weights)

                self.fetch(ahead, "routed")
                middle, bound = self.output(stream, o, w, layer)
                inner = self.inner_norm(middle, bound.length, w, layer)
                F.wait(*self.stage(w, "plain", "routed"))
                end, bound, neurons = self.neurons(middle, bound, inner, w, layer)
                left = SimpleNamespace(
                    tables=[inner.table], hashed=stream.hashed + o.hashed + inner.hashed, weights=[w]
                )
                capped = sum(stream.scale.number([plane]) for plane in stream.scale.fields["over"])
                stream = self.outer_norm(end, bound.length, layer["outer"])
                F.hash(*inner.hashed)
                self.hash_stream(stream, guard, capped)
                if layer["rotary"]:
                    F.settle(heads.q_sum, heads.k_sum)
                self.tick(3, stream.table, *heads.tables)
                self.tick(4, *neurons)
                inner.lay()
        with F.tag("end"):
            self.tick(1, *left.tables)
        if not layers:
            with F.tag("end"):
                self.tick(2, *left.hashed, open=left.weights)
            ends.judge(self.head_input(stream))

    def hash_stream(self, stream, guard, capped=0, closing=None):
        """The probe's earlier sums join the tables that are closing, or else the stream's."""
        if not guard:
            return self.hash(*stream.hashed)
        sums, earlier = guard.probe(stream.x, capped)
        self.hash(*stream.hashed, sums)
        (closing or stream.hashed).extend(earlier)

    def make_axes(self, slots, positions):
        F, shape, config = self.F, self.shape, self.F.program.header["config"]
        spans, (rows, columns), self.own_span = (
            config["positions"] // 32,
            tiles(config),
            axes(span=positions // 32),
        )  # The last is a request's.
        for axis in axes(
            slot=slots,
            span=spans,
            pos=32,
            keyspan=spans,
            key=32,
            tile=len(rows),
            query=shape["queries"],
            part=2,
            two=2,
            three=3,
            pair=2,
            other=2,
            share=F.card.size,
        ):
            setattr(self, axis, axis)
        self.cut_spans()
        self.token = self.slot, self.span, self.pos
        self.T = flat((F.card, self.token))
        self.D = self.part, *split("d", shape["width"] // 2, 2, 2, 3 if shape["width"] % 5 else 5, 32)
        self.code = stream_code(self.settings)
        self.wide = self.feature_axes(self.code)
        self.H, self.C = split("head", shape["key_heads"], 2, 2), split("c", HEAD // 2, 32)
        self.K = *self.H, self.pair, *self.C
        self.Q = self.query, *self.K
        self.N = {kind: split(kind, shape[kind], 4, GROUP // 32, 32) for kind in ("dense", "neurons")}
        self.owner, self.E = F.another_card("owner"), split("expert", shape["experts"] // F.card.size, 4)

        position = self.span, self.pos
        self.first = F.public(position, [1] + [0] * (32 * spans - 1))
        self.not_first = F.public(position, [0] + [1] * (32 * spans - 1))
        self.turn = [F.public((self.own_span, self.pos, self.C), x) for x in (self.cos, self.sin)]
        self.swap = F.public((self.pair, self.other), [[0, -1], [1, 0]])
        self.triangle = F.map(self.tile, (self.span, self.keyspan), rows * spans + columns)
        self.tile_row = F.map(self.tile, self.span, rows)
        self.later = F.public(self.tile, 1 * (rows == columns)) * F.public(
            (self.pos, self.key), np.triu(np.ones((32, 32), int), 1)
        )
        self.packing, self.listed = None, {}

    def cut_spans(self):
        """Their axis may be several."""

    def feature_axes(self, code):
        return self.two if code.features == 2 else self.three, *self.D[code.inputs - 1 :]

    def rotate(self, y):
        cos, sin = map(self.packing.by_position, self.turn) if self.packing else self.turn
        return cos * y + sin * (self.swap * y.at({self.pair: self.other})).sum(self.other)

    def share_slots(self, nested):
        """Positions count within a request's text, and other keys are treated like later ones."""
        self.packing = layout = Layout(self.F, self.T, self.own_span.size, nested)
        self.listed = layout.listed
        self.first, self.not_first = (layout.once(layout.by_position(a), self.T) for a in (self.first, self.not_first))
        self.later += layout.foreign(self.triangle)

    # Declarations and steps

    def ends(self):
        unit, digits = self.settings["unit"], [weight_digits(key, self.settings) for key in ("embedding", "head")]
        words = self.settings.get("words", {})
        unknown = {"stops": []} if words.get("vocabulary", VOCABULARY) != VOCABULARY else {}  # Requests name their own.
        return self.ENDS(
            self.F,
            self.T,
            self.D,
            unit,
            logit_bits(self.settings),
            *digits,
            inputs=self.D if fine_head(self.settings) else self.wide,
            place_runs=16 * (logit_bits(self.settings) <= 24),
            layout=self.packing,
            safeguard=self.safeguard,
            shut=not self.LONG and self.settings.get("chunk", 1) - 1,  # The last row of a chunk takes the next warmth.
            **{"start": START} | unknown | {k: x for k, x in words.items() if x is not None},
        )

    def head_input(self, stream):
        if not fine_head(self.settings):
            return stream.features
        code = stream.code.code
        assert len(code.coefs) == self.code.bits + 3, "a fine head needs three extra bits"
        X = self.stored("head/input", self.with_ones(code[2:] + code[1] - 2 * self.code.half - 1), self.D, 2)
        self.call("head_input", {}, {"x": stream.x}, {"out": X})
        return X

    def shapes(self, i):
        routed = self.settings["layers"][i]["router"]
        layer = self.settings["layers"][i]
        N, own = (self.neuron_axes(layer, k) for k in (0, -1))
        inputs = self.feature_axes(inner_code(layer))
        half = {"gate": (N, inputs), "up": (N, inputs), "down": (self.D, N)}
        shapes = {
            "q": (self.Q, self.wide),
            "k": (self.K, self.wide),
            "v": (self.K, self.D if finer_v(layer) else self.wide),
            "first_k": self.K,
            "first_v": self.K,
            "o": (self.D, self.Q),
        } | half
        inputs = self.D if is_narrow(layer) else inputs
        if routed:
            half = {"gate": (own, inputs), "up": (own, inputs), "down": (self.D, own)}
            shapes |= {"router": (self.share, self.E, self.D)} | {
                f"routed_{key}": (self.owner, self.E, x) for key, x in half.items()
            }
        return shapes

    def neuron_axes(self, layer, k):
        """Of its half k, which may have a size of its own."""
        usual = self.N["neurons" if layer["router"] else "dense"]
        if self.OF_FRAMES or (n := len(layer["halves"][k]["groups"])) * GROUP == size(usual):
            return usual
        return self.N.setdefault((n, usual), (*split(f"groups{n}_", n, 4), *usual[2:]))

    def weights(self, i):
        layer, shapes = self.settings["layers"][i], self.shapes(i)

        def rows_and_columns(on):
            cuts = [k for k in range(1, len(on)) if size(on[:k]) % self.F.card.size == 0]
            k = next((k for k in cuts if size(on[k:]) <= LONGEST_ROW), len(on))
            return on[:k], on[k:]

        return self.F.weights(
            f"layer{i}",
            {key: (*rows_and_columns(flat(shapes[key])), weight_digits(key, self.settings, layer)) for key in shapes},
        )

    @staticmethod
    def stage(w, *stages):
        kind = lambda key: (
            "routed" if key.startswith("routed") else "plain" if key in ("gate", "up", "down") else "attention"
        )
        return [w[key] for stage in stages for key in w if kind(key) == stage]

    def fetch(self, w, *stages):
        self.F.fetch(*self.stage(w, *stages))

    def table(self, name, on, fields, hashed=False, words=False):
        """A table with an entry for each token and index of the axes 'on'. Its slots are the best run of these axes."""
        *on, lanes = flat((on, self.pos) if words else on)
        filled = hashed and self.ROWS == ROWS  # Without rules, any run of entries can be a place.
        ends = range(len(on), -1, -1) if name == "o/rest" and not self.LONG else (len(on), len(on) - (not (filled or self.LONG and name == "stream")))
        runs = [
            (i, j)
            for j in ends
            for i in range(j + 1)
            if size(on[i:j]) * sum(fields.values()) <= self.ROWS and self.may_be_slots(on[i:j], words)
            if i == j or name not in ("queries", "keys") or 32 % size(on[i:]) == 0  # as the pass lays them
        ]
        i, j = max(runs, key=lambda run: size(on[slice(*run)]))
        rest, along = on[:i] + on[j:], self.token[:2] if words else self.token
        t = self.F.table(
            f"{self.name}/{name}",
            (along, rest),
            on[i:j],
            lanes,
            fields,
            rest,
            hashed or words,
            4 if words else ALIGN,
            ROWS * filled,
        )
        self.layouts[t] = {"fields": fields, "slots": t.abreast, "skip": size(on[j:]), "align": t.align}
        return t

    def may_be_slots(self, on, words):
        return True

    def stored(self, name, a, on, digits):
        return self.F.stored(f"{self.name}/{name}", a, (self.T, on), digits)

    def call(self, name, args, reads, writes):
        tables = {role: self.layouts.pop(t) for role, t in writes.items() if any(t is known for known in self.layouts)}
        self.run(name, args | {"tables": args.get("tables", {}) | tables}, reads, writes)

    def run(self, name, args, reads, writes):
        with self.F.tag(f"pass/{name}"):
            self.F.call(f"ints_{name}", args, reads, writes)

    def hash(self, *tables):
        self.F.hash(*tables)

    def tick(self, number, *tables, open=()):
        with self.F.tag(f"tick{number}"):
            self.F.tick(*tables, open=open)

    # What depends on the model. A frame (frame.py) commits these numbers and rounds these bounds up.

    def weight_size(self, w):
        layer = self.settings["layers"][int(found[1])] if (found := re.match(r"layer(\d+)", w.name)) else {}
        return 1 << weight_bits(w.name.removesuffix("/lines").split("/")[-1], self.settings, layer) - 1

    def fitted(self, name, data, on=()):
        return self.F.public(on, data) if on else data

    def bound(self, name, value):
        return value

    # The steps that the wide frame (wide.py) extends

    def divisor(self, name, roots, norm):
        if norm.get("floor"):
            raise ValueError("only the wide frame's norms have a floor")
        return roots.root + 1

    def features(self, name, code, bits):
        return self.stored(name, self.feature_forms(code, bits), self.feature_axes(code), 1)

    def with_ones(self, n):
        return n

    def largest_sum(self):
        return self.sum

    def logits(self, sums, bound):
        return sums, bound

    def choose(self, logits, best, bound):
        """Shows that best is the largest logit. Returns what the call writes for that, and the first such expert as a one-hot."""
        F, E = self.F, (self.share, *self.E)
        choice = self.table("choice", E, {"gap": bits_for(size(E) * (2 * bound + 1)), "hot": 1}, words=True)
        experts, number = F.buffer(f"{self.name}/experts", "list", self.T), F.public(E, range(size(E)))
        choice.never(choice.hot, choice.gap)
        F.rule(choice.hot.sum(E) - 1)
        F.rule(size(E) * (best - logits) + number - (number * choice.hot).sum(E) - choice.gap)
        return {"choice": choice, "experts": experts}, choice.hot.hot(E, experts).at({self.share: self.owner})

    def check_reach(self, reach):
        reach_room(reach)  # It refuses a reach that no head could keep.

    def head_factor(self, name, sums, reach):
        return 1, reach

    def scaled(self, name, turned, sums, scale, on):
        return self.fitted(name, scale, [axis for axis in on if axis != self.pair]) * turned

    def largest_entry(self, layer, name, pair, most):
        """Of q or k, from the length of a pair."""
        return pair

    def head_limits(self, layer, score, lengths):
        return score, lengths

    def largest_update(self, layer, update, longest):
        return update, longest

    def scores(self, products, layer):
        return self.fitted("boost", layer["q"].get("boost", 1)) * products

    # Helpers

    def length(self, peak):
        return peak * (isqrt(self.shape["width"]) + 1)

    def floor_rules(self, t, numerator, divisor):
        self.F.rule(t.m * divisor + t.rest - numerator)
        self.F.rule(t.rest + t.room + 1 - divisor)

    def from_planes(self, features, code, bits):
        """Tells how to make features again."""
        args = {"code": code.args, "first": min(bits.coefs), "tables": {"code": self.layouts[bits.table]}}
        features.unpack = lambda: self.F.program.call(
            "ints_features", args, {"code": bits.table.planes}, {"features": features.array}
        )
        return features

    def feature_forms(self, code, bits):
        def form(i, j):
            return sum(int(c) * bits[b] for b, c in enumerate(code.coefs[i, j])) + (0 if i else int(code.constant[j]))

        out, parts = self.feature_axes(code), self.D[: code.inputs - 1]
        on = *parts, out[0]
        return sum(self.F.map((), on, k) * form(*divmod(k, code.features)) for k in range(size(on))).sum(parts)

    # Norms

    def norm_words(self, name, V, length, norm, more=None, free=False):
        """The tables that hold L - 1 and m."""
        least, most = isqrt(norm["eps"]) + 1, isqrt(length**2 + norm["eps"]) + 1
        assert most <= norm["target"] < 1 << 60, f"{self.name}/{name}: m could be 0"
        n = bits_for(most)
        roots = self.table(f"{name}/length", (), {"root": n, "rest": n + 1, "room": n + 1}, words=True)
        scale = self.table(
            f"{name}/scale", (), floor_fields(norm["target"], least, most) | (more(most) if more else {}), words=True
        )
        roots.divisor = self.divisor(name, roots, norm)
        if not free:
            self.F.rule(
                roots.root * roots.root + roots.rest - (V * V).sum(self.D) - self.fitted(f"{name}_eps", norm["eps"])
            )
            self.F.rule(roots.rest + roots.room - 2 * roots.root)
            self.floor_rules(scale, norm["target"], roots.divisor)
        return roots, scale

    def new_stream(self, bits, carry):
        """The hashed table, its code, and what is stored."""
        hashed = self.table("stream", self.D, {"code": bits}, hashed=True)
        code, extra = hashed.code, bits - self.code.bits
        stores = {
            "carry": self.stored("carry", carry, (), 4),
            "x": self.stored("stream/x", 2 * code - ((1 << bits) + (1 << extra) - 1), self.D, 2),
            "features": self.features("stream/features", self.code, code[extra:]),
        }
        self.from_planes(stores["features"], self.code, code[extra:])
        return hashed, code, stores

    def outer_norm(self, V, length, norm, free=False):
        extra, unsigned, carry = norm.get("extra", 3), norm.get("unsigned", 0), norm.get("carry", CARRY_BITS)
        bits, top, shift = self.code.bits + extra, norm["top"], norm["shift"]
        roots, scale = self.norm_words(
            "outer",
            V,
            length,
            norm,
            free=free,
            more=lambda most: {
                "fraction": CARRY_SHIFT,
                "carry": carry,
                "over": bits_for((norm["gain"] * most >> CARRY_SHIFT) + 1),
            },
        )
        scale.never(scale.over, (1 << carry) - 1 - scale.carry)
        gain = self.fitted("gain", norm["gain"])
        self.F.rule(
            gain * roots.divisor
            + (1 << CARRY_SHIFT - 1)
            - scale.fraction
            - (1 << CARRY_SHIFT) * (scale.carry + scale.over)
        )

        hashed, code, stores = self.new_stream(bits, scale.carry)
        writes = {"length": roots, "scale": scale, "code": hashed} | stores
        if not free:
            excess = excess_planes((norm["target"] >> shift) + (1 << extra - 1), bits, top, unsigned)
            t = writes["table"] = self.table("stream/rest", self.D, {"low": shift, "top": top, "excess": excess})
            beyond = (1 << bits - top) * (t.top + clamp_rules(t, t.top, top, unsigned)) - (
                (1 << bits - 1) + (1 << extra - 1)
            )
            t.rule(scale.m * V - (t.low + (1 << shift) * beyond) - tensor(1 << shift) * code[: bits - top])
            self.F.rule(
                t.top - code[bits - top :]
            )  # The first rule fixes the table, so its copies do without this one.
        self.call("norm", norm | {"bits": bits, "code": self.code.args}, {"sum": V}, writes)
        length = (norm["target"] >> shift - 1) + self.length(2)
        return SimpleNamespace(
            **writes | {"hashed": [roots, scale, hashed], "peak": (1 << bits) + 7 << carry, "length": length << carry}
        )

    def inner_norm(self, V, length, w, layer):
        norm, code = layer["inner"], inner_code(layer)
        roots, scale = self.norm_words("inner", V, length, norm)
        t, extra = self.inner_table("inner", scale.m * V, layer, layer["router"]), norm.get("extra", 3)
        features = self.features("inner/features", code, t.code[extra:])
        return self.lay_inner(
            V,
            w,
            layer,
            roots,
            scale,
            features,
            {"table": t},
            [self.from_planes(features, code, t.code[extra:])],
            layer["router"] and (self, t),
        )

    def inner_table(self, name, scaled, layer, router):
        norm, code = layer["inner"], inner_code(layer)
        extra, unsigned = norm.get("extra", 3), norm.get("unsigned", 0)
        assert extra == 3 or not is_narrow(layer)
        bits, top, shift = code.bits + extra, norm["top"], norm["shift"]
        fields = {
            "low": shift,
            "code": bits,
            "excess": excess_planes((norm["target"] >> shift) + (1 << extra - 1), bits, top, unsigned),
        }
        t = self.table(
            name,
            self.D,
            fields | ({"routed": router["bits"] + extra + 1 + code.bits + is_narrow(layer)} if router else {}),
        )
        whole = (
            t.code
            + (1 << bits - top) * clamp_rules(t, t.code[bits - top :], top, unsigned)
            - ((1 << bits - 1) + (1 << extra - 1))
        )
        t.rule(scaled - (t.low + (1 << shift) * whole))
        return t

    def lay_inner(self, V, w, layer, roots, scale, features, late, stores, routing):
        """'routing' is what routes, and its table."""
        norm, code = layer["inner"], inner_code(layer)
        made = SimpleNamespace(
            args=norm | {"bits": code.bits + norm.get("extra", 3), "code": code.args},
            reads={"sum": V},
            hashed=[roots, scale],
            late=late,
            stores=stores,
            writes={"length": roots, "scale": scale, "features": features},
            hot=None,
            best=None,
            rows={
                "multipliers": self.F.buffer(
                    f"{self.name}/multipliers", "int", self.T, digits=digits_for(norm["target"])
                )
            },
        )
        if routing:
            routing[0].route(routing[1], w, layer, made)
        self.call("norm", made.args, made.reads, made.writes | made.rows)
        args = {key: x for key, x in made.args.items() if key != "sigmoid"}
        return SimpleNamespace(
            **made.writes,
            table=late.get("table"),
            hashed=made.hashed,
            hot=made.hot,
            best=made.best,
            stores=stores,
            lay=lambda: self.call("inner_table", args, {"sum": V} | made.rows, late),
        )

    def route(self, t, w, layer, made):
        F, norm, router, code = self.F, layer["inner"], layer["router"], inner_code(layer)
        extra = norm.get("extra", 3)
        x = self.stored("inner/x", 2 * t.code - ((1 << code.bits + extra) + (1 << extra) - 1), self.D, 2)
        bound = ((norm["target"] >> norm["shift"] - 1) + self.length(2)) * self.length(self.weight_size(w["router"]))
        logits, bound = self.logits((x * w["router"]).sum(self.D), bound)
        sigmoid = place_curve(router["sigmoid"], -bound, bound)
        ((least, most),) = curve_range(sigmoid, [(-bound, bound)])
        assert 0 <= least and most <= 1 << router["bits"]
        words = self.table("share", (), sigmoid["fields"], words=True)
        made.best, (share,) = curve_rules(words, sigmoid)
        chosen, made.hot = self.choose(logits, made.best, bound)

        cut = router["bits"] + extra + 1
        if is_narrow(layer):
            cut, code, made.args["narrow"] = router["bits"] + narrow_cut(code), SPLIT, True
        t.rule(share * x + (2 * code.half + 1 << cut - 1) - t.routed)
        made.args |= {"sigmoid": sigmoid, "share_bits": router["bits"]}
        made.reads["router"], made.hashed = w["router"], made.hashed + [words, chosen["choice"]]
        made.rows["shares"], made.late["x"] = F.buffer(f"{self.name}/shares", "int", self.T, digits=digits_for(most)), x
        made.writes |= {
            "x": F.buffer(f"{self.name}/router/x", "int", x.axes, digits=2),
            "share": words,
            **chosen,
            "routed_features": self.features("routed/features", code, t.routed[cut:]),
        }
        made.stores.append(self.from_planes(made.writes["routed_features"], code, t.routed[cut:]))

    # Attention

    def head_sums(self, stream, w, finer):
        sums = {name: (stream.features * w[name]).sum(self.wide) for name in "qk"}
        sums["v"] = (stream.x * w["v"]).sum(self.D) if finer else (stream.features * w["v"]).sum(self.wide)
        return sums, {name: w[f"first_{name}"] for name in "kv"}

    def store_sums(self, sums):
        return {}

    def key_heads(self):
        return size(self.H)

    def project(self, stream, w, layer):
        v, finer = layer["v"], finer_v(layer)
        sums, firsts = self.head_sums(stream, w, finer)
        for name, scale in ("k", 1), ("v", 1 << finer):
            sums[name] = self.not_first * sums[name] + scale * self.first * firsts[name]
        reach = max(self.sum, self.weight_size(w["first_k"]))
        queries = self.table("queries", self.Q, {"rest": layer["q"]["shift"]})
        keys = self.table(
            "keys",
            self.K,
            {
                "rest": layer["k"]["shift"],
                "low": v["shift"] + finer,
                "code": v["bits"],
                "excess": excess_planes((reach >> v["shift"]) + 1, v["bits"], v["top"]),
            },
        )
        writes, pairs, lengths = {"queries": queries, "keys": keys} | self.store_sums(sums), [], []
        for name, t, on in ("q", queries, self.Q), ("k", keys, self.K):
            y, shift, scale, turn, most = sums[name], layer[name]["shift"], layer[name]["scale"], 1, reach
            if layer["rotary"]:
                y = writes[f"{name}_sum"] = writes.get(f"{name}_sum") or self.stored(f"{name}/sum", y, on, 3)
                factor, most = self.head_factor(name, y, reach)
                y = self.rotate(factor * y)
                turn = int((self.rotary**2).sum(0).max() if self.most_keys else (self.cos**2 + self.sin**2).max())
            elif name == "q" and self.LONG:
                y, turn = self.warmth * y, max(*self.settings["warmth"], self.WARMEST) ** 2
            y = self.scaled(name, y, writes.get(f"{name}_sum"), scale, on)
            writes[name] = self.stored(name, (y + (1 << shift - 1) - t.rest) / (1 << shift), on, 2)
            t.whole(writes[name], 15)
            pairs.append(
                (
                    np.reshape(scale, (-1, self.key_heads(), HEAD // 2))
                    * (np.frompyfunc(isqrt, 1, 1)(2 * turn * most**2) + 1)
                    >> shift
                )
                + 2
            )
            assert self.largest_entry(layer, name, pairs[-1].max(), most) <= holds(2), f"{self.name}: {name} could leave its digits"
            if "reach" in layer[name]:
                self.check_reach(unmultiplied(layer[name])["reach"])
                lengths.append(
                    (
                        np.reshape(layer[name]["reach"], (-1, self.key_heads())) * (isqrt(turn - 1) + 1)
                        >> shift - self.FINER
                    )
                    + isqrt(HEAD)
                )
        self.lengths = lengths
        bound = lengths[0].astype(object) * lengths[1] if lengths else (pairs[0] * pairs[1]).sum(-1)

        half, cell = 1 << v["bits"] - 1, v["bits"] - v["top"]
        whole = keys.code + (1 << cell) * clamp_rules(keys, keys.code[cell:], v["top"]) - half
        keys.rule(sums["v"] + (1 << v["shift"] + finer - 1) - (keys.low + (1 << v["shift"] + finer) * whole))
        assert half <= holds(2)
        writes["v"] = self.stored("v", keys.code - half, self.K, 2)
        reads = {"features": stream.features, "first_k": w["first_k"], "first_v": w["first_v"]} | {
            f"w{name}": w[name] for name in "qkv"
        }
        if finer:
            reads["x"] = stream.x
        self.call("project", {key: layer[key] for key in ("rotary", "q", "k", "v")}, reads | self.listed, writes)
        bound, lengths = self.head_limits(
            layer,
            int(bound.max()) * layer["q"].get("boost", 1),
            [int(x.max()) for x in lengths or [x * isqrt(HEAD // 2) for x in pairs]],
        )
        return SimpleNamespace(**writes, tables=[queries, keys], bound=bound, peak=half, lengths=lengths)

    def by_heads(self, fields):
        """A place has all key heads if they fit, and otherwise a head's queries."""
        return size(self.H) * sum(fields.values()) <= (ROWS if self.ROWS == ROWS else 384)

    def score_chunk(self, rest, n):
        """A chunk's places each take coins."""
        return (self.slot, rest) if n > 2048 else self.slot

    def place_exp(self, curve, bound, later=True):
        """Returns it, the ceiling that a later key's gap counts from, the top's weight and the largest weight."""
        if "cells" in curve:
            return self.place_cells(curve, bound, later)
        window = 1 << curve["low"]
        ceiling = (
            bound + window + 1 + (1 << bits_for(max(2 * bound, window)))
        )  # It sets a plane that no other gap reaches.
        for spare in range(4):  # Spare planes fill the rows up to a multiple of eight.
            exp = place_curve(curve, 0, (ceiling if later else bound) + bound << spare)
            if self.by_heads(exp["fields"]) or -self.query.size * sum(exp["fields"].values()) % 8 < 4:
                break
        last = window + (window << exp["fields"]["over"])  # the largest gap that the planes can spell
        first, near, far = (np.array(curve_range(exp, [r, r])) for r in ((0, 0), (0, window), (window + 1, last)))
        first, most = int(first[:, 0].prod()), int(near[:, 1].prod())
        assert (
            exp["offset"] == -1 and first > 0 and near.min() >= 0 and not far[0].any()
        ), f"{self.name}: not a curve for exp"
        assert (
            max(near[1, 1], far[1, 1]) < 896 and far.min() >= 0 and most <= holds(3)
        ), f"{self.name}: a weight could leave its code"
        return exp, ceiling, first, most

    def place_cells(self, curve, bound, later=True):
        """The forms read six planes within a unit, so that the pass can list them."""
        last = max(bits_for(2 * bound), curve["cell"] + curve["pins"])  # The ceiling sets this plane.
        exp = place_cells(curve, (1 << last) - (not later))
        grain, window = exp["cell"] - 6, len(exp["units"]) << exp["cell"]
        read = {i for form in exp["gates"] + exp["forms"] for i, c in enumerate(form[1:]) if c}
        assert (
            read.isdisjoint([*range(grain), *range(exp["cell"] + exp["pins"], exp["fields"]["gap"])])
            and window >> grain <= 2048
        )
        planes = curve_planes(exp, np.r_[0, 1 + (np.arange((window >> grain) + (64 << exp["pins"])) << grain)])
        coarse, fine = (curve_value(form, planes) for form in exp["forms"])
        assert (
            coarse.min() >= 0
            and not coarse[1 + (window >> grain) :].any()
            and (coarse * fine).min() >= 0 < coarse[0] * fine[0]
        ), f"{self.name}: not a curve for exp"
        assert (
            -128 <= fine.min() and fine.max() < 896 and coarse.max() < 2**15 - 128 and (coarse * fine).max() <= holds(3)
        ), f"{self.name}: a weight could leave its code"
        return exp, (1 << last) + bound + window + 1, int(coarse[0] * fine[0]), int((coarse * fine).max())

    SHORT_SUMS = False  # whether the prover's time may tell of a layer's own bound

    def attend(self, heads, layer):
        n = size((self.own_span, self.pos))
        row = self.weigh(heads, layer, bound := self.bound("score", heads.bound), keys := self.most_keys or n)
        if (
            self.SHORT_SUMS and heads.bound < 2**31 <= bound
        ):  # The bound of a class needs long sums, and this layer doesn't.
            row.args["own"] = heads.bound
        if max(layer["o"]["shift"] - 17, layer["q"]["shift"], layer["k"]["shift"]) > 31 and self.most_keys:
            raise ValueError(f"{self.name}: the pass takes shifts of at most 48 for o, and 31 for q and k")
        sure, row.largest = row.largest, row.largest // keys * n
        return self.average(heads, layer, row, sure)

    def weigh(self, heads, layer, bound, keys, more=0):
        """The table of scores, and a row's sums over it. The row's total will be at most so many keys' weights, and more."""
        F, span, pos, key, tile = self.F, self.span, self.pos, self.key, self.tile
        H, scale, n = (self.query, *self.H), layer["o"]["scale"], size((self.own_span, pos))
        k, v = (a.at({span: self.keyspan, pos: key}) for a in (heads.k, heads.v))

        if bound >> SCORE_BITS:
            raise ValueError(f"{self.name}: a score could pass 2^{SCORE_BITS}")
        exp, ceiling, first, most = self.place_exp(layer["exp"], bound)
        least, largest = first * layer["far"]["near"] // 4 if more else first, keys * most + more
        assert min(scale) >= largest, f"{self.name}: m could be 0"
        if self.most_keys == TURNS and min(scale) < 18 * TURNS * first:
            raise ValueError(f"{self.name}: o is too coarse for {TURNS} keys; functions/ints/cells.py has the step longer")

        floor = floor_fields(2 * max(scale) + least, 2 * least, 2 * largest)
        words = self.table("heads", H, {"top": bits_for(2 * bound), "ties": bits_for(n - 1)} | floor, words=True)
        t, on = self.score_table(f"{self.name}/scores", tile, exp["fields"], n)
        gap, (coarse, fine) = (cell_rules if "units" in exp else curve_rules)(t, exp)
        boost = layer["q"].get("boost", 1)
        scores = self.scores((self.triangle * heads.q * k).sum(span, self.keyspan, self.pair, self.C), layer)
        top = (self.tile_row * (words.top - bound - ceiling)).sum(span)
        t.rule(ceiling + top - self.later * top - scores - gap)

        def store(name, a, digits):
            return F.stored(f"{self.name}/{name}", a, on, digits)

        if "units" in exp:
            t.rule(t.gap[exp["fields"]["gap"] - 1] - self.later)
            mark, starts = t.top, np.arange(len(exp["units"])) << exp["cell"]
        else:
            window = 1 << exp["fields"]["low"]
            t.never(t.below, window - 1 - t.low)
            t.rule(
                t.over[bits_for(2 * bound // window | 1)] - self.later
            )  # So it has no weight, whether or not the bound holds.
            mark, starts = t.below, window // 8 * np.arange(8)
        # A stored mark follows the product to its point. That bars slopes, which get a second claim on a narrow table.
        direct = "units" in exp and F.plan and (2**62 if self.most_keys else size(flat(on)[1:])) >= F.engine.settings.slopes
        coarse, fine, at_top = (
            store("coarse", coarse, 2),
            store("fine", fine, 2),
            mark if direct else store("at_top", mark, 1),
        )
        P, steps = (
            store("P", coarse * fine, digits_for(most)),
            curve_value(exp["forms"][0], curve_planes(exp, 1 + starts)).tolist(),
        )
        steps = list(dict.fromkeys(steps)) if "units" in exp else steps
        codes = F.program.codes(
            f"{self.name}/codes",
            steps,
            step=coarse.array,
            factor=fine.array,
            product=P.array,
            **{} if direct else {"mark": at_top.array},
        )
        return SimpleNamespace(
            marks=(self.tile_row * at_top).sum(tile, key),
            total=(self.triangle * P).sum(tile, self.keyspan, key),
            mix=(self.triangle * P * v).sum(tile, self.keyspan, key),
            least=least,
            largest=largest,
            words=words,
            args={"exp": exp, "bound": bound, "ceiling": ceiling, "boost": boost},
            reads={"q": heads.q, "k": heads.k, "v": heads.v} | self.listed,
            writes={"scores": t, "coarse": coarse, "fine": fine, "P": P, "codes": codes, "heads": words}
            | ({} if direct else {"at_top": at_top}),
        )

    def score_table(self, name, tile, fields, n):
        """Returns it, and the axes of the stores beside it."""
        by_heads = self.by_heads(fields)
        rest, slots = (self.query, self.H) if by_heads else (self.H, (self.query,))
        if not (by_heads or self.LONG or self.OF_FRAMES or min(4, size(self.H)) < self.query.size <= ROWS // sum(fields.values())):
            by_heads, rest, slots, n = True, (self.query, self.H[0]), self.H[1:], TURNS
        if not (self.LONG or self.OF_FRAMES or size(flat((rest,))).bit_count() == 1):  # The draws' groups then don't mix heads and rows.
            n = TURNS
        t = self.F.table(
            name, (self.slot, tile, self.pos, rest), slots, self.key, fields, self.score_chunk(rest, n), align=ALIGN
        )
        self.layouts[t] = {
            "fields": fields,
            "slots": size(slots),
            "skip": 1 if by_heads else size(self.H),
            "align": ALIGN,
        }
        return t, (self.F.card, self.slot, tile, self.pos, self.query, self.H, self.key)

    def average(self, heads, layer, row, sure):
        """From a row's sums to o, which surely fits its planes up to this total."""
        F, H, words, scale, shift = self.F, (self.query, *self.H), row.words, layer["o"]["scale"], layer["o"]["shift"]
        F.rule(row.marks - 1 - words.ties, on=(on := getattr(row, "on", ())))
        nearest = 1 - layer["o"].get("down", 0)  # m is rounded down, if o has no room to spare.
        coarser = getattr(row, "coarser", 1)  # A row's m may count in larger steps (FUNCTION.md, Past a chunk).
        F.rule(2 * coarser * row.total - (words.rest + words.room + 1), on=on)
        F.rule(
            (2 * words.m - nearest) * (words.rest + words.room + 1) + 2 * words.rest - 4 * self.fitted("o", scale, H)
        )

        mix = self.stored("mix", row.mix, self.Q, digits_for(row.largest * heads.peak))
        bits = layer["o"].get("bits", 16)  # Fewer are a two's complement.
        hashed, rest = self.table("o", self.Q, {"code": bits}, hashed=True), self.table(
            "o/rest", self.Q, {"low": shift}
        )
        value = (
            hashed.code - (1 << 15) if bits == 16 else hashed.code[: bits - 1] - (1 << bits - 1) * hashed.code[bits - 1]
        )
        lowered = self.stored("o/value", value - 128, self.Q, 2)  # So two digits hold any code.
        o, peak = lowered + 128, ((max(scale) + nearest * sure // 2) * heads.peak >> shift) + 1
        assert peak < 1 << bits - 1, f"{self.name}: o could leave its planes"
        rest.rule(coarser * words.m * mix + (1 << shift - 1) - rest.low - (1 << shift) * o)
        more = ({"signed": True} if bits < 16 else {}) | ({} if nearest else {"down": True})
        self.call(
            "attend",
            row.args | {"scale": scale, "shift": shift} | more,
            row.reads,
            row.writes | {"mix": mix, "o": lowered, "code": hashed, "table": rest},
        )
        self.hash(words, hashed)
        return SimpleNamespace(
            value=self.raised(o, lowered),
            lowered=lowered,
            peak=peak,
            table=rest,
            scores=row.writes.get("scores") or row.scores,
            hashed=[words, hashed],
        )

    def raised(self, o, lowered):
        return Virtual(f"{self.name}/o/raised", o, lowered.axes)

    def output(self, stream, o, w, layer):
        weight = layer["o"]["weight"]
        update = weight * size(self.Q) * o.peak * self.weight_size(w["o"])
        longest = (
            weight * size(self.Q) * o.peak * layer["o"]["column"] if "column" in layer["o"] else self.length(update)
        )
        bound = SimpleNamespace(peak=stream.peak + update, length=stream.length + longest)
        V = stream.carry * stream.x + self.fitted("weight", weight) * (o.value * w["o"]).sum(self.Q)
        V = self.stored("middle", V, self.D, digits_for(bound.peak))
        self.call(
            "output",
            {"weight": weight, "bits": bits_for(self.weight_size(w["o"]))},
            {"carry": stream.carry, "x": stream.x, "o": o.lowered, "wo": w["o"]},
            {"out": V},
        )
        return V, bound

    # Neurons

    def activation(self, name, gate, up, N, half):
        """From the sums to h. Returns the table and the stored tensors by role, and a bound on h for each group."""
        F, steps, groups, shift = self.F, Steps(half["stages"]), half["groups"], half["shift"]
        most = half.get("sum", self.sum)
        reach = [half.get("gate_sum", most) * group["gate"] for group in groups]
        left = bits_for(
            max(self.bound(name + "reach", max(*reach, steps.weights[-1])) - sum(steps.weights), steps.weights[-1] - 1)
        )
        fields = {"left": left, "sign": 1, "steps": len(steps.weights), "rest": shift}
        t = F.table(f"{self.name}/{name}neurons", (N[:2], self.token), N[2], N[3], fields, chunk=N[:2], align=ALIGN)
        self.layouts[t] = {"fields": fields, "slots": N[2].size, "skip": 1, "align": ALIGN}
        steps_rules(t, half["stages"])

        # The last form is the argument over the gate's scale, so that this stays out of the product with the weights.
        form, plane = axes(**{"form": 4, f"plane{t.width - shift}": 1 + t.width - shift})
        argument = [1 << i for i in range(left)] + [-(1 << left) - sum(steps.weights), *steps.weights]
        coefs = self.fitted(
            name + "silu", [steps.coefs(group, x, left) for group, x in zip(groups, reach)], (N[:2], self.three, plane)
        )
        times = 1 + self.fitted(name + "times", [GATE_SCALES // group["gate"] - 1 for group in groups], N[:2])
        coefs = (F.map(self.three, form, range(3)) * coefs).sum(self.three) + times * F.public(
            (form, plane), np.pad([argument], [(3, 0), (1, 0)])
        )
        a, b, v, argument = t.varying_forms(coefs, form, plane, multiples={3: t.form(dict(enumerate(argument)))})
        t.rule(GATE_SCALES * gate - argument)

        a_peak, b_peak, s_peak = zip(*map(steps.peaks, groups, reach))
        peaks = [(s * most >> shift) + 1 for s in s_peak]
        assert (
            max(a_peak) <= holds(2) and max(b_peak) <= holds(1) and max(self.sum, *s_peak, *peaks) <= holds(3)
        ), f"{self.name}: a neuron could leave its digits"
        assert name or most <= holds(3), f"{self.name}: only routed sums may have four digits"
        a, b, u = (
            self.stored(name + "a", a, N, 2),
            self.stored(name + "b", b, N, 1),
            self.stored(name + "u", up, N, max(3, digits_for(most))),
        )
        s = self.stored(name + "s", a * b + v, N, 3)
        h = self.stored(name + "h", (s * u + (1 << shift - 1) - t.rest) / (1 << shift), N, 3)
        t.whole(h, 23)
        F.known(u, half.get("sum", self.largest_sum()))  # by the lengths of a norm's output and of a line
        totals = [
            min((steps.together(group, half.get("gate_sum", most), most) >> shift) + GROUP, GROUP * peak)
            for group, peak in zip(groups, peaks)
        ]
        return {"table": t, "a": a, "b": b, "s": s, "u": u, "h": h}, peaks, totals

    def halves(self, layer):
        """Each one's name, what lays it, and its neurons."""
        return [(name, self, self.neuron_axes(layer, k)) for k, name in enumerate(("", "routed_")[: 1 + bool(layer["router"])])]

    def neurons(self, before, bound, inner, w, layer):
        keep = layer["keep"]
        V, update, longest, tables = self.fitted("keep", keep) * before, 0, 0, []
        reads, writes = {"before": before} | ({"experts": inner.experts} if layer["router"] else {}), {}
        for half, (name, m, N) in zip(layer["halves"], self.halves(layer), strict=True):

            def sums(x, key, inputs):
                reads[name + key] = w[name + key]
                return (
                    (inner.hot * x * w[name + key]).sum(self.owner, self.E, inputs)
                    if name
                    else (x * w[key]).sum(inputs)
                )

            features = reads[name + "features"] = getattr(inner, name + "features")
            narrow = bool(name) and is_narrow(layer)
            x = features * self.F.public(self.two, [1, 128]) if narrow else features
            gate, up = (sums(x, key, features.axes[len(self.T) :]) for key in ("gate", "up"))
            if name:  # Without a store, the copies' rule would need a sum-check over experts, groups and inputs.
                gate = writes["routed_gate_sums"] = m.stored("routed_gate_sums", gate, N, 3 + narrow)
            made, peaks, totals = m.activation(name, gate, up, N, half)
            counts = [half["weight"]] * (len(peaks) - 1) + [half["weight"] * half.get("loud", 1)]
            V += sums(self.fitted(name + "counts", counts, N[:2]) * made["h"], "down", N)
            total = sum(c * x for c, x in zip(counts, totals))
            update += self.weight_size(w[name + "down"]) * total
            longest += half.get("column", self.length(self.weight_size(w[name + "down"]))) * total
            writes |= {name + role: x for role, x in made.items()}
            tables.append(made["table"])
        update, longest = self.largest_update(layer, update, longest)
        V = writes["out"] = self.stored(
            "end", V, self.D, digits_for(min(keep * bound.peak + update, keep * bound.length + longest))
        )
        whole = lambda g: g | {"line": long_line(g)[: 8 if any(g["line"][2:]) else 2]}  # as cards read it
        self.call("neurons", {"keep": keep, "halves": [x | {"groups": [*map(whole, x["groups"])]} for x in layer["halves"]]}, reads, writes)
        return V, SimpleNamespace(length=keep * bound.length + longest), tables
