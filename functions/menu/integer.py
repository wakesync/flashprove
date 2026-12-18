# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The integer function's layer (functions/ints) as kinds of the menu: attention, dense, and experts whose share scales the input. See FUNCTION.md."""

from math import isqrt
from types import SimpleNamespace

import numpy as np

from functions.ints.frame import LOOSE, Measured
from functions.ints.frame import word_range as frame_range
from functions.ints import joined
from functions.ints.rules import ALIGN, Llama
from functions.ints.settings import (
    GROUP,
    HEAD,
    bits_for,
    inner_code,
    rotary_table,
    stream_code,
    weight_bits,
    weight_digits,
)
from functions.ints.small import Small
from functions.menu import angles
from functions.menu.kinds import Family
from plan.function import axes
from plan.tensors import flat, size

EMBEDDING = 2**22 + 128 * 257  # the largest size of an entry
BITS = {"turns": 1, "cap": 44, "inner_cap": 44, "often": 16}


def word_range(name):
    if bits := angles.BITS.get(name[:-4]):
        return 1 << bits - 1, bits
    return (0, BITS[name]) if name in BITS else frame_range(name)


def turns_of(c, rotary, positions):
    """Cosines and sines, each on (position, pair)."""
    return angles.of_base(rotary, positions)["table"] if c.get("fixed") else rotary_table(rotary, positions)


class Integer(Family, Small, Measured):
    """'settings' are the class's, or in an open program the model's. 'measured' has the model's words and the calls' arguments."""

    late, frugal = True, False
    SHORT_SUMS = True
    PARTS = [("block", "plain", "experts")]  # A kind, and those of which it has just one.
    HEAD_BYTES = 1, 0, 0
    FAMILY, PREFIX = "ints", ""

    def __init__(self, menu, settings, measured=None):
        self.join(menu, self.FAMILY)
        self.settings, self.shape, self.sum, self.measured = settings, settings["shape"], settings["sum"], measured
        self.public = menu.settings[self.family]
        if "join" in menu.settings and self.FAMILY == "ints":
            self.PARTS = [*self.PARTS, ("block", "near", "far")]
        self.limits, self.needs, self.private, self.words, self.layouts, self.reruns = (
            self.public["limits"],
            {},
            {},
            {},
            {},
            [],
        )
        self.own_layers = (measured or self).settings["layers"]
        self.code, self.packing = stream_code(settings), menu.layout
        for axis in axes(pair=2, other=2, share=self.F.card.size):
            setattr(self, axis, axis)
        self.C, self.own_span, self.within = (
            axes(c0=HEAD // 64, c1=32),
            axes(span=self.span.size),
            axes(n2=GROUP // 32, n3=32),
        )
        self.wide, self.owner = (self.three, *self.D), self.F.another_card("owner")
        self.swap = self.F.public((self.pair, self.other), [[0, -1], [1, 0]])
        first = self.F.public(self.position, np.arange(size(self.position)) == 0)
        self.first, self.not_first = (
            self.packing.once(self.packing.by_position(a), self.T) if self.packing else a for a in (first, 1 - first)
        )
        self.tile, self.triangle, self.tile_row, self.later = (
            menu.folded.tile,
            menu.folded.tiles,
            menu.folded.rows,
            menu.folded.later,
        )
        self.name = "model"
        self.own_axes()

    def own_axes(self):
        self.query, self.H = self.axis("query", "queries"), (
            self.axis("head0", "key_heads", 4),
            *axes(head1=2, head2=2),
        )
        self.K = *self.H, self.pair, *self.C
        self.Q, self.E = (self.query, *self.K), (self.axis("expert0", "experts", 4 * self.F.card.size), axes(expert1=4))
        self.routed_neurons = *self.in_parts("routed0", "neurons", GROUP), *self.within
        self.cos, self.sin = self.rotary = np.array(
            turns_of(self.menu.settings, self.settings["rotary"], self.menu.longest), "<i8"
        )
        self.tables_of_angles = [
            self.fitted(name, x, (self.menu.all_spans, self.pos, self.C)) for name, x in zip(("cos", "sin"), self.rotary)
        ]
        if self.menu.settings.get("fixed"):
            self.steps = angles.words(self, [angles.of_base(self.settings["rotary"], self.menu.longest)], (), self.C)

    @staticmethod
    def switches(layer):
        return {
            "block": bool(layer),
            "plain": bool(layer) and not layer["router"],
            "experts": bool(layer and layer["router"]),
        }

    def layer(self, i, own):
        """The view of layer i. 'own' has the model's settings for it, if it has any."""
        far = own and own.get("far", not own["rotary"])
        parts = {"near": own and not far, "far": far} if "join" in self.menu.settings else {}
        views = self.kinds(f"layer{i}", self.switches(own) | parts)
        if block := views["block"]:
            block.far = views.get("far")
            block.plain, block.routed, block.own = (
                views["plain"],
                views["experts"],
                own if self.is_open else self.settings["layers"][0],
            )
            for m in filter(None, views.values()):
                m.own = block.own
            live = GROUP * len(own["halves"][0]["groups"]) if own else 0
            block.dense = *self.menu.in_parts("n0", "dense", GROUP, f"layer{i}/dense", live, self.family), *self.within
        return block

    def declared(self):
        """Its weights' axes and digits, by kind."""
        inputs, N, own = self.feature_axes(inner_code(self.own)), self.routed_neurons, (self.owner, self.E)
        yield self, {
            "q": (self.Q, self.wide),
            "k": (self.K, self.wide),
            "v": (self.K, self.wide),
            "first_k": self.K,
            "first_v": self.K,
            "o": (self.D, self.Q),
        }
        yield self, {"gate": (self.dense, inputs), "up": (self.dense, inputs), "down": (self.D, self.dense)}
        if self.routed:
            yield self.routed, {
                "router": (self.share, self.E, self.D),
                "routed_gate": (own, N, inputs),
                "routed_up": (own, N, inputs),
                "routed_down": (own, self.D, N),
            }

    def needs_entries(self):
        yield self, (self.D[0], self.query, self.H[0], *self.dense[: 1 + ("columns" in self.menu.settings)])
        yield self.routed, (self.E[0], *self.routed_neurons[: 1 + ("columns" in self.menu.settings)])

    def digits(self, key):
        return weight_digits(key, self.settings)

    def start(self, given, into):
        self.into = into
        self.leave(self.outer_norm(self.local(given), self.length(EMBEDDING), self.settings["start"]))

    def block(self, stream, w, into):
        layer, self.into = self.own if self.routed else self.own | {"router": None, "halves": self.own["halves"][:1]}, into
        left = getattr(stream, self.family)
        stream = SimpleNamespace(
            **vars(left)
            | {key: self.local(getattr(stream, key)) for key in ("x", "features")}
            | {"carry": self.local(left.carry)}
        )
        heads = self.project(stream, w, layer)
        o = self.attend(heads, layer)
        self.menu.settling[heads.queries] = [heads.q_sum, heads.k_sum] if layer["rotary"] else []
        middle, bound = self.output(stream, o, w, layer)
        inner = self.inner_norm(middle, bound.length, w, layer)
        self.F.wait(*(x for key, x in w.items() if key.startswith("routed_")))
        end, bound = self.neurons(middle, bound, inner, w, layer)
        self.leave(self.outer_norm(end, bound.length, layer["outer"]))
        self.lay_late(inner.lay)

    def leave(self, stream):
        """What the next layer reads beside x and the features."""
        setattr(self.into, self.family, stream)
        self.into.tables.append(stream.scale)
        self.into.caps_later += sum(stream.scale.number([plane]) for plane in stream.scale.fields["over"])

    def new_stream(self, bits, carry):
        into = self.into
        assert bits == into.table.width
        self.note_layout(into.table)
        return (
            into.table,
            into.table.code,
            {"carry": self.stored("carry", carry, (), 4), "x": into.x, "features": into.features},
        )

    def note_layout(self, table):
        self.layouts[table] = {
            "fields": {"code": table.width},
            "slots": size(table.slots),
            "skip": 1,
            "align": table.align,
        }

    def features_again(self, table, features, _):
        self.note_layout(table)
        self.from_planes(features, self.code, table.code[table.width - self.code.bits :]).unpack()

    def forms(self, code):
        """The stream's x and features."""
        extra = len(code.coefs) - self.code.bits
        return 2 * code - (1 << len(code.coefs)) - ((1 << extra) - 1), self.feature_forms(self.code, code[extra:])

    def head_input(self, stream, into):
        self.call("head_input", {}, {"x": stream.x}, {"out": into})

    # What the class fixes, and what the model says

    def limit(self, name, value=0):
        name = "start/" * (self.name == "start") + name
        self.needs[name] = max(self.needs.get(name, 0), value)
        return self.limits.get(name, self.needs[name])

    def length(self, peak):
        """The class's widths come from its limits alone."""
        return peak * (isqrt(self.shape["width"] - self.settings.get("least", 0)) + 1) if self.is_open else 1

    def highest_peak(self):
        return isqrt(2**127 // self.menu.rooms["width"])

    def logits(self, sums, bound):
        return sums, self.bound("logit", bound)

    def leave_rooms(self, layer):
        """The one-time proof works these out. It needs the caps on lines instead."""
        before, width = self.settings["start"] if self.name == "layer0" else layer["outer"], self.shape["width"]
        self.fitted("cap", cap := self.code.cap(before, width, self.sum))
        self.fitted("often", -(-self.sum**2 // cap))
        self.fitted("inner_cap", inner_code(layer).cap(layer["inner"], width, self.sum))

    def fitted(self, name, data, on=()):
        if self.is_open:
            self.words.setdefault(self.name, {})
            return self.menu.shown(
                f"{self.name}/{self.family}/{name}", super().fitted(name, data, on), on, word_range(name)
            )
        _, data = self.measured.words.get(self.name, {}).get(name, (0, None)) if self.measured else (0, None)
        return self.menu.told(
            f"{self.name}/{self.family}/{name}", on, data if on or data is None else data[0], word_range(name)
        )

    def heat(self, name, layer):
        if name != "q" or "join" not in (c := self.menu.settings):
            return 1, 0
        return (1 << joined.WARMTH_BITS if layer["rotary"] else c["warmest"]), joined.WARMTH_BITS

    def warm(self):
        """The factor on queries of layers that don't turn, by the chunk."""
        own = (self.measured or self).settings.get("warmth") if self.lives else None
        return self.menu.told("model/ints/warm", axes(heat=joined.CHUNKS), own, (0, joined.WARMTH_BITS + 1))

    def weight_size(self, w):
        return 1 << weight_bits(w.name.removesuffix("/lines").split("/")[-1], self.settings, {}) - 1

    def call(self, name, args, reads, writes):
        key = f"{self.name}/{name}/{args.get('which', 'gain' in args)}"
        args = (
            self.private.setdefault(key, args)
            if self.is_open
            else self.measured.private.get(key, {}) if self.measured else {}
        )
        Llama.call(self, name, args | {"slots": self.slot.size}, reads, writes)

    def project(self, stream, w, layer):
        turns, (cos, sin) = self.fitted("turns", int(layer["rotary"])), map(self.menu.in_slot, self.tables_of_angles)
        self.turn = turns * cos + (1 - turns), turns * sin
        return Llama.project(self, stream, w, layer)

    # Tables and calls

    def table(self, name, on, fields, hashed=False, words=False):
        fields = fields | {
            field: self.limit(f"{name}/{field}", fields[field])
            for field in LOOSE.get(name.split("/")[-1], ())
            if field in fields
        }
        *on, lanes = flat((on, self.pos) if words else on)
        i = self.first_slot(on, sum(fields.values()))
        t = self.F.table(
            f"{self.name}/{self.PREFIX}{name}",
            (self.token[:2] if words else self.token, on[:i]),
            on[i:],
            lanes,
            fields,
            on[:i],
            hashed or words,
            4 if words else ALIGN,
        )
        self.layouts[t], t.long_ticks = {"fields": fields, "slots": size(on[i:]), "skip": 1, "align": t.align}, True
        return t

    def by_heads(self, fields):
        return True

    def score_table(self, name, tile, fields, n):
        (row, fold), chunk = tile, (tile[1], self.query, self.H[0])
        t = self.F.table(name, (self.slot, row, self.pos, chunk), self.H[1:], self.key, fields, chunk, align=ALIGN)
        self.layouts[t], t.long_ticks = {"fields": fields, "slots": size(self.H[1:]), "skip": 1, "align": ALIGN}, True
        return t, t.axes

    def hash(self, *tables):
        """The next tick does."""

    def run(self, name, args, reads, writes):
        super().run(name, args, reads, writes)
        while self.reruns:
            self.lay_late(self.reruns.pop())

    def queue(self, *chain):
        self.reruns += sum(chain, [])

    def lay_late(self, step):
        F, line, call = self.F, len(self.F.program.lines), len(self.F.calls)
        step()
        F.late_calls.append((line := F.program.lines[line], F.calls[call]))
        F.whole_calls[line] = hasattr(line, "optional")

    # The inner norm, with a table for each kind

    def inner_norm(self, V, length, w, layer):
        norm, code, router = layer["inner"], inner_code(layer), self.public["layers"][0]["router"]
        (roots, scale), extra = self.norm_words("inner", V, length, norm), norm.get("extra", 3)
        tables = {
            m: m.inner_table(name, m.local(scale.m) * m.local(V), layer, own)
            for m, name, own in ((self.plain, "inner", None), (self.routed, "routed/inner", router))
            if m
        }
        features = self.stored(
            "inner/features",
            self.with_constants(code, sum(self.feature_forms(code, t.code[extra:]) for t in tables.values())).as_written(),
            self.feature_axes(code),
            1,
        )
        stores = [self.from_planes(features, code, t.code[extra:]) for m, t in tables.items() if m.lives]
        late = {"table" if m.lives else f"idle{i}": t for i, (m, t) in enumerate(tables.items())}
        inner = self.lay_inner(
            V, w, layer, roots, scale, features, late, stores, self.routed and (self.routed, tables[self.routed])
        )
        self.menu.remade += inner.stores
        return inner

    def with_constants(self, code, forms):
        return forms

    def route(self, t, w, layer, made):
        super().route(t, w, layer, made)
        made.args["room"] = self.menu.rooms["experts"]

    def choose(self, logits, best, bound):
        """Experts are numbered as in the class's room."""
        F, E, most = self.F, (self.share, *self.E), self.menu.rooms["experts"]
        choice = self.table("choice", E, {"gap": bits_for(most * (2 * bound + 1)), "hot": 1}, words=True)
        experts, number = F.buffer(f"{self.name}/experts", "list", self.T), self.count(E)
        choice.never(choice.hot, choice.gap)
        F.rule(choice.hot.sum(E) - 1)
        F.rule(most * (best - logits) + number - (number * choice.hot).sum(E) - choice.gap, on=choice.axes)
        return {"choice": choice, "experts": experts}, choice.hot.hot(E, experts).at({self.share: self.owner})

    def halves(self, layer):
        return [("", self, self.dense), ("routed_", self.routed, self.routed_neurons)][: 1 + bool(self.routed)]

    def neurons(self, before, *args):
        after, bound, tables = (super() if self.is_open else super(Measured, self)).neurons(before, *args)
        for V in before, after:
            self.F.known(V, self.highest_peak())  # by peak_room
        for t in tables:
            t.long_ticks = True
        return after, bound
