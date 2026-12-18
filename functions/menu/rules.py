# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One function for all models of a class (FUNCTION.md). Every layer has all kinds, and the model's words switch them on.

    python3 -m functions.menu.rules CLASS WEIGHTS OUT [--open] [--set '{...}']

writes OUT/proof.jsonl, with the class's program and the words beside it, and OUT/setup.jsonl. WEIGHTS is a folder that fill.py made.
Without a model there it takes a sample. With --sample N it plans that one, and hands kit.py what its audit finds.
An open program has only the model's own kinds and sizes, and shows its words.
"""

import argparse
import gc
import json
import os
import pickle
import re
import sys
from collections import Counter
from functools import cache, partial
from hashlib import blake2b
from importlib import import_module
from math import isqrt
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from functions.ends.layout import Layout
from functions.gained.capped import Capped
from functions.gained.rules import Gained
from functions.ints.as_text import cells_of, text
from functions.ints.cells import in_cells
from functions.ints.frame import with_reach
from functions.ints.settings import ONES, framed_head_cap
from functions.ints.small import ENGINE
from functions.ints.joined import WARMTH_BITS
from functions.menu import classes, far_super
from functions.menu.ends import Shared
from functions.menu.broad import Broad
from functions.menu.deal import Deal
from functions.menu.far import Pool, Reaching
from functions.menu.far_super import ReachingHybrid
from functions.menu.far_wide import ReachingBroad
from functions.menu.folded import Folded
from functions.menu.hybrid import Hybrid
from functions.menu.integer import Integer, turns_of
from functions.menu.kinds import Family
from functions.menu.long_ends import Moved
from functions.super.format import CODE, STREAM, WEIGHTS
from functions.super.recipes import Recorded
from functions.versions import rules
from functions.super.gadgets import Lower
from plan.audit import resting
from plan.equation import TOY, Settings
from plan.formulas import unpack
from plan.function import axes, new_array
from plan.rooms import Mask, Size, alive, is_roomy, roomy
from plan.tensors import Axis, Leaf, Tensor, Virtual, flat, size
from plan.words import Words
from statement import narrow, required

COLUMNS, PLACE, LAYERS_A_TREE = 2**14, 512, 2  # as in functions/super
VECTORS = re.compile(r"first_.|.*_(scale|bias|taps|keep|least)|bonus|rate|skip|floor")
LIMB = 48  # A longer word is given as two.
WIDTH = 32  # of a margin
FETCH_COST = 60  # as a recipe's


class Planned(Recorded):
    """Recipes go by name, and stores of kinds that exclude each other may share a buffer."""

    def __init__(self, *args, **options):
        self.named, self.shared, self.buffers, self.budgets = {}, {}, {}, {}
        super().__init__(*args, **options)
        write = self.program.write
        self.program.write = (
            lambda path: self.place_late_calls() or self.late_calls.clear() or write(path)
        )  # while sizes have their rooms

    def weights(self, name, shapes, *args, **more):
        return super().weights(name, shapes, *args, **{"tiles": self.budgets.get(name)} | more)

    def calling(self, name, scope, args=None, **more):
        self.named[scope] = len(self.recipes)
        return super().calling(name, scope, (args or {}) | {"scope": scope}, **more)

    def common(self, role, made, on):
        """The first such array, which has the slots of all that share it, on these axes."""
        wide = (*self.shared[role], *on[len(self.shared[role]) :])
        first = self.buffers.setdefault(
            role, new_array(self.program, "int", made.buffer.name, wide, made.buffer.digits)
        )
        assert first.buffer.digits == made.buffer.digits
        return first.but(axes={a: a.size for a in on[1:]})

    def store(self, name, *args):
        stored = super().store(name, *args)
        if name in self.shared:
            stored.array = self.common(name, stored.array, stored.axes)
            self.steps[-1] = stored.array, *self.steps[-1][1:]
        return stored

    def note(self, name, *args, **more):
        leaf = super().note(name, *args, **more)
        if name in self.shared:
            self.common(name, leaf.array, leaf.axes)
            leaf.array = self.writes[name] = self.buffers[name]
            self.steps[-1] = leaf.array, *self.steps[-1][1:]
        return leaf


class Menu:
    KINDS = {"ints": Integer, "super": Hybrid, "gained": Gained, "wide": Broad}
    REACHING = {"ints": Reaching, "super": ReachingHybrid, "wide": ReachingBroad}  # for requests of several chunks

    def __init__(self, settings, model, is_open=False, blind=False, trial=False, steps=True, held=True, **options):
        """With 'blind', an open program's fitted words are unknown numbers of their sizes, for plan.unique and plan.forced."""
        self.held = held
        self.settings, self.model, self.is_open, self.blind, self.frame, self.rooms = (
            settings,
            model,
            is_open,
            blind,
            settings["ints"],
            settings["rooms"],
        )
        self.takes_steps, self.longest = steps, classes.longest(settings)
        whole = classes.in_room(settings, self.longest) if settings["positions"] < self.longest else classes.in_one_slot(settings)
        self.sizes, self.roomy, self.switches, self.words = classes.sizes(settings, model), {}, {}, {}
        self.cut, self.ticked, masks = {*settings.get("cut", ())}, {}, dict(Mask.made)
        trace = lambda c: traced(json.dumps([classes.uncut(c) | {"tiles": {}}, model if is_open else None]), model)
        self.closes, self.due = None if trial else trace(whole)[0], {}
        if classes.uncut(settings) != settings:
            self.due = trace(settings)[1] if steps and not (is_open or options.get("once")) else {}
            Mask.made.clear(), Mask.made.update(masks)
        self.sized_by = lambda: [  # Beside cut kinds nothing may read these.
            m for name, m in Mask.made.items() if self.cut and m is not masks.get(name) and not (m.unit or m.name in self.switches)
        ]
        self.F = F = Planned(
            "menu",
            settings["cards"],
            config=classes.config(settings, model),
            **options | ({} if is_open or not options.get("plan", True) else paged(settings)),
        )
        self.name_class(options.get("once"))
        F.program.told.framed, F.whole_bits, F.weight_size = not is_open, 88, self.weight_size
        F.budgets = {name: tuple(map(tuple, x)) for name, x in settings.get("tiles", {}).items()}
        self.make_axes(options.get("once"))
        self.make_families()
        self.plain = Family()
        self.plain.join(self, "all")
        self.settling, self.remade, self.streams = {}, [], []
        self.pool, self.far_pages = Pool(), {}  # by a far tick's place in its group
        self.late_pages = []  # those for prescribed tables in the ticks after the layers
        self.pages = (
            {}
        )  # by the places of a page: those that each tick takes for prescribed tables, and for hashed ones
        self.schedule()
        F.stated_masks = self.sized_by()
        if steps and F.plan and settings.get("room") and not (options.get("once") or classes.shut_out(settings, model)):
            self.save_memory()

    def name_class(self, once):
        F, c, further = self.F, self.settings, sorted(self.settings["usual"].keys() & {"gained", "wide"})
        F.program.header["model"] = f"Menu 1, class {digest_of(c, self.model if self.is_open else None)}" + rules(
            F, "ints", "super", *further, *c.keys() & {"finer"}, *["dealt"] * ("join" in c)
        )
        F.lineup = F.plan and lineup(c)

    def make_families(self):
        """An open program has the model's alone. Otherwise an open trial gives the fitted words."""
        c, model, is_open = self.settings, self.model, self.is_open
        own = "settings" in model and with_reach(model["settings"])
        home = classes.in_one_slot(c) if classes.shut_out(c, model) else c
        self.measured = own and not is_open and Menu(home, model, True, trial=True, plan=False).families[model["family"]]
        self.families = {}
        for name in (
            name
            for name in self.KINDS
            if name in c["usual"] and name in ([model["family"]] if is_open else c.get("families", self.KINDS))
        ):
            lives = model["family"] == name
            given = (
                (own if is_open else c[name], lives and self.measured)
                if name in ("ints", "wide")
                else (model["config"] if lives else None,)
            )
            self.families[name] = (self.KINDS | (self.REACHING if self.deal and name not in c.get("without", ()) else {}))[name](self, *given)
        if "join" in c and self.F.plan and "ints" in self.families and not (is_open or self.deal):  # Other rooms read this word.
            self.F.program.told.add((warm := self.families["ints"].warm()).name, warm.data, warm.range)

    # Axes and words

    def axis(self, name, key, grain=1, mask=None, live=None, family="all"):
        """It counts so many entries at a time. Its mask is the model's, or a layer's own."""
        room, usual = self.rooms[key] // grain, max(self.settings["usual"][family][key] // grain, 1)
        live = self.sizes[key] if live is None else live
        assert live % grain == 0 and live <= room * grain, f"{live} {key} don't fit the class"
        self.roomy[name] = room
        return Axis(name, live // grain if self.is_open else roomy(mask or name, room, live // grain, usual))

    def in_parts(self, name, key, grain, mask=None, live=None, family="all"):
        """The same as two axes. With the setting 'columns', they count parts of at most so many entries, and groups in a part."""
        if not (most := self.settings.get("columns")):
            return self.axis(name, key, grain, mask, live, family), Axis("n1", 1)
        groups = (self.sizes[key] if live is None else live) // grain
        parts = next(n for n in range(1, groups + 2) if groups % n == 0 and groups // n * grain <= most) * bool(groups)
        made = []
        for own, room, n, usual in (name, self.rooms[key] // most, parts, 1), (
            name + "_groups",
            most // grain,
            groups // (parts or 1),
            most // grain,
        ):
            assert n <= room, f"{groups * grain} {key} don't fit the class"
            self.roomy |= {own: room} if room > 1 else {}
            # The groups' mask serves a single part.
            made.append(
                Axis(
                    own,
                    n if self.is_open else roomy(own.replace(name, mask or name), room, n, usual) if room > 1 else 1,
                )
            )
        return tuple(made)

    def full(self, axis):
        """The same axis with all of its room."""
        if axis not in self.roomy:
            return axis
        return Axis(f"all_{axis}", self.roomy[axis]) if self.is_open else axis.sized(self.roomy[axis])

    def narrowed(self, a, axis):
        """From the full axis to its live entries."""
        if axis not in self.roomy:
            return a
        return (
            (self.F.map(axis, full := self.full(axis), range(axis.size)) * a).sum(full)
            if self.is_open
            else a * self.F.public(axis, [1] * axis.size)
        )

    def switch(self, name, on):
        return self.switches.setdefault(name, roomy(name, 1, int(bool(on))))

    @cache
    def like_unit(self, name, room):
        return roomy(f"{name}/{room}", room, like=self.switches[name])

    def like(self, unit, room):
        return self.like_unit(next(name for name, x in self.switches.items() if x is unit), room)

    def told(self, name, on, data, limits):
        """'data' has the live entries, or is None for zeros. A word plus the offset has so many bits."""
        if name in self.words:
            return self.words[name]
        on, (offset, bits) = flat(on), limits
        filled = np.zeros([int(a.size) for a in on], object)
        if data is not None:
            live = [getattr(a.size, "live", a.size) for a in on]
            filled[tuple(map(slice, live))] = (
                np.asarray(data, object)[tuple(map(slice, live))]
                if np.shape(data) == filled.shape
                else np.reshape(np.array(data, object), live)
            )
        assert not np.any(filled + offset >> bits), f"{name} doesn't fit its bits"
        if bits > LIMB:
            word = self.told(name + "/low", on, filled % 2**LIMB, (0, LIMB)) + 2**LIMB * self.told(
                name + "/high", on, filled >> LIMB, (0, bits - LIMB)
            )
        else:
            word = self.F.told(name, on, filled, max(offset, 2**bits - offset))
            word.limits, word.range = limits, (-offset, 2**bits - 1 - offset)
        return self.words.setdefault(name, word)

    def shown(self, name, value, on, limits):
        return self.told(name, on, None, limits) if self.blind else value

    def word(self, name, value, limits):
        return value if self.is_open else self.told(name, (), value, limits)

    def model_numbers(self):
        """Words that only the one-time proof reads."""
        width, own = self.sizes["width"], self.model.get("settings")
        if self.model["family"] == "gained":
            return {
                "wide": isqrt(width) + 1,
                "half_root": isqrt(width) // 2,
                "turn": 0,
                "head_cap": self.model["config"]["head_cap"],
            }
        if not own:
            return {
                "wide": isqrt(width) + 1,
                "half_root": isqrt(width) // 2,
                "turn": 0,
                "head_cap": WEIGHTS["head"].bound ** 2 * 4096 // width >> 2 * (self.sizes["ends"]["gain"] > 64),
            }
        if self.model["family"] == "wide":
            return {
                "wide": isqrt(width - own.get("least", 0)) + 1,
                "half_root": isqrt(width) // 2,
                "turn": 0,
                "head_cap": framed_head_cap(own, ONES),
            }
        cos, sin = turns_of(self.settings, own["rotary"], self.longest)
        return {
            "wide": isqrt(width - own.get("least", 0)) + 1,
            "half_root": isqrt(width) // 2,
            "turn": isqrt(int((cos**2 + sin**2).max()) - 1) + 1,
            "head_cap": framed_head_cap(own, 0),
        }

    def make_axes(self, once):
        F, c = self.F, self.settings
        spans, grain = c["positions"] // 32, c["channels"]
        self.slot, self.span, self.pos, self.keyspan, self.key, self.two, self.three = axes(
            slot=c["slots"], span=spans, pos=32, keyspan=spans, key=32, two=2, three=3
        )
        self.position = self.span, self.pos
        self.all_spans = Axis("all_spans", self.longest // 32) if "lengths" in c else Axis("span", spans)
        self.T = F.card, self.slot, *self.position
        self.D = self.axis("d0", "width", grain), *flat(
            axes(**{f"d{i}": 2 for i in range(1, (grain // 32).bit_length())}, d=32)
        )
        self.layout = c.get("packed") and not once and Layout(F, self.T)
        self.listed = {"layout": self.layout.first} if self.layout else {}
        self.folded = Folded(F, self.span, self.pos, self.keyspan, self.key, self.layout)
        self.deal = "chunks" in c and not once and Deal(F, c, self.slot, self.span, self.pos, self.folded.row, self.keyspan)

    def in_slot(self, table):
        """The first spans of a table for the longest request."""
        if self.all_spans.size == self.span.size:
            return table if self.all_spans == self.span else table.at({self.all_spans: self.span})
        first = self.F.map(own := Axis("span", self.span.size), self.all_spans, range(own.size))
        return (first * table).sum(self.all_spans)

    # Streams

    def by_family(self, pick):
        """The sum of each family's tensor, where it is the model's."""
        return sum(m.switch() * pick(m) for m in self.owners)

    def stream(self, name):
        """The code is common. What x and the features are depends on the family."""
        F, T, D = self.F, self.T, self.D
        table = F.table(f"{name}/stream", (T[1:], D[0]), D[1:-1], D[-1], {"code": STREAM.bits}, D[0], True, 8)
        forms = {m.family: m.forms(table.code) for m in self.owners}
        s = SimpleNamespace(
            table=table,
            tables=[table],
            step=0,
            caps=0,
            caps_later=0,
            ints=SimpleNamespace(carry=0),
            wide=SimpleNamespace(carry=0),
        )
        s.x = F.stored(f"{name}/x", self.by_family(lambda m: forms[m.family][0]), (T, D), 2)
        s.features = F.stored(f"{name}/features", self.by_family(lambda m: forms[m.family][1]), (T, self.three, D), 1)
        s.note = (
            self.step_note(name, next(m for m in self.owners if m.family == "super").T) if "super" in forms else None
        )
        self.streams.append(s)
        self.left_blank(code=table, x=s.x, features=s.features)
        return s

    def left_blank(self, **writes):
        """The audit reads a program for a family that the room refuses. No kind writes these there."""
        any(m.lives for m in self.owners) or self.F.call("menu_same", {"slots": self.slot.size}, {}, writes)

    def middle(self, layer, mixer, before):
        """The stream between a layer's two blocks. Without a first block it is the one before."""
        F, D, name, through = self.F, self.D, f"{layer.name}/middle", layer.views["through"]
        table = mixer and F.table(f"{name}/stream", (mixer.token, D[0]), D[1:-1], D[-1], {"code": STREAM.bits}, D[0], True, 8)
        x, features = (
            a + (through.local(b) if through else 0)
            for a, b in zip(layer.forms(table.code) if mixer else (0, 0), (before.x, before.features))
        )
        s = SimpleNamespace(
            table=table,
            tables=[],
            step=0,
            caps=0,
            x=F.stored(f"{name}/x", x, (layer.T, D), 2),
            features=F.stored(f"{name}/features", features, (layer.T, self.three, D), 1),
            note=self.step_note(name, layer.T),
        )
        self.streams += [s] * bool(mixer and mixer.lives)
        return s

    def step_note(self, name, T):
        return Leaf("step", T, array=self.F.buffer(f"{name}/step", "int", T, digits=5))

    def same(self, m, name, **pairs):
        """Copies buffers."""
        self.F.call(
            "menu_same",
            {"slots": m.slot.size},
            {"in_" + role: a for role, (a, _) in pairs.items()},
            {role: b for role, (_, b) in pairs.items()},
        )

    def identity(self, i, stream, into):
        if m := self.plain.on(f"layer{i}", "identity", i >= self.sizes["layers"]):
            self.F.rule(rule := into.table.code - stream.table.code, on=m.T)
            rule.never = (
                not i
            )  # ranges.py shows that the first layer is none, so no model shows this rule to the audit.
            self.same(
                m,
                "identity",
                code=(stream.table, into.table),
                x=(stream.x, into.x),
                features=(stream.features, into.features),
            )

    # The schedule

    def ends(self):
        c, own, D = self.settings, self.sizes["ends"], self.D
        self.inputs = self.axis("head_byte", "bytes", 1, live=own["bytes"]), *D
        self.F.plan and self.F.terms.begun.add("head_byte")  # by Ranges.state_switches
        digits = own["digits"] if self.is_open else Size(2, own["digits"])
        guard = c["safeguard"] and c["safeguard"] | {"layers": c["layers"]}
        kind, keys = Shared, ("gain", "used", "stops")
        if "gained" in c["usual"]:
            own, keys = {"capped": 0} | own, (*keys, "capped")
            kind = partial(Capped, capped=self.word("model/capped", own["capped"], (0, 1)))
        if c.get("chunks"):
            assert kind is Shared, "the family gained has no long requests"
            kind = partial(Moved, chunks=c["chunks"])
        return kind(
            self.F,
            self.T,
            D,
            classes.UNIT,
            WIDTH,
            3,
            digits,
            inputs=self.inputs,
            layout=self.layout,
            safeguard=guard if self.F.plan else None,
            channels=(self.full(D[0]), *D[1:]),
            narrowed=lambda a: self.narrowed(a, D[0]),
            gain=self.word("model/gain", own["gain"], (0, 7)),
            own={key: own[key] for key in keys},
            at_once=c["at_once"],
            shut="chunks" not in c and classes.context(c),
            **c["ends"],
        )

    def head_input(self, stream, digits):
        byte, code = self.inputs[0], stream.table.code
        assert all(
            len(code.coefs) == m.code.bits + 3 for m in self.owners if m.family in ("ints", "wide")
        ), "a fine head needs three extra bits"
        fine = lambda m: code[2:] + code[1] - 2 * m.code.half - 1
        forms = {
            "ints": lambda m: self.F.map((), byte, 0) * fine(m),
            "super": lambda m: m.coded(code, byte, CODE),
            "wide": lambda m: self.F.map((), byte, 0) * m.head_form(fine(m)),
        }
        own = {m: m.head_input(stream) for m in self.owners if m.family == "gained"}
        forms["gained"] = lambda m: self.F.map((), byte, 0) * own[m]
        X = self.F.stored("head/input", self.by_family(lambda m: forms[m.family](m)), (self.T, self.inputs), digits)
        self.left_blank(out=X)
        for m in self.owners:
            m.name = "head"
            (
                m.head_input(stream, X)
                if isinstance(m, Integer)
                else self.same(m, "head", out=(own.get(m, stream.features), X))
            )
        return X

    def schedule(self):
        F, ends, self.ticks, self.roots, self.paged = self.F, self.ends(), [], [], []
        owners = [m for family in self.families.values() if (m := family.on("start", "family", family.lives))]
        self.owners = [m for m in owners if self.serves(m)]
        given, ends.fewer = ends.embed(), self.settings.get("fewer", 0)
        guard, layers = ends.safeguard, [self.layer(i) for i in range(self.settings["layers"])]
        self.unused = {*ends.tables, ends.head, *([*guard.tables, guard.weights] if guard else [])}
        self.coming = self.weights(layers)
        if not self.takes_steps:
            return
        F.fetch(*(x for w in self.coming[:2] for x in w.values()))
        self.stream_now = stream = self.stream("start")
        for m in self.owners:
            m.start(given, stream)
        assert self.owners, "this room doesn't serve the model's family"
        for m in set(owners) - set(self.owners):
            F.rule(rule := stream.table.code[:1].sum(self.D) - 2**20, on=m.T)  # It fails where the family is on.
            rule.never = not classes.serves(self.settings, m.family)  # Else samples of that family show it to the audit.
        self.probe(guard, stream, stream.caps)
        if self.settings.get("start_apart", True):  # Else the first tick sets the rooms for hashed pages.
            self.roots.append(own := {t for t in F.tables if t.hashed and not t.fixed and t.name.startswith("start")})
            self.count_pages(own, [])
            F.hash(*sorted(own, key=F.tables.index))
        for i, views in enumerate(layers):
            w, *self.coming = self.coming
            with F.tag(f"layer{i}"):
                F.wait(
                    *(
                        x
                        for family, own in w.items()
                        for key, x in own.items()
                        if not (family == "ints" and key.startswith("routed_"))
                    )
                )
                self.stream_now = into = self.stream(f"layer{i}")
                for m in filter(self.serves, views):
                    with F.tag(m.family):
                        m.block(stream, w[m.family], into)
                self.identity(i, stream, into)
                self.probe(guard, into, stream.caps_later + into.caps)
                stream = into
                ahead = [x for layer in self.coming[1:2] for own in layer.values() for x in own.values()]
                first = [
                    x for x in ahead if x.name.endswith("ints/routed_gate")
                ]  # Such experts start earlier.
                if self.deal and (i % self.settings["group"] == self.settings["group"] - 1 or not self.coming):
                    self.pool.close()
                self.tick(soonest=first, sooner=[x for x in ahead if not x.name.endswith("ints/routed_gate")])
        with F.tag("end"):
            F.fetch(ends.head)
            self.tick()  # The last neurons make room for the head.
            ends.judge(
                self.head_input(stream, ends.head["lines"].array.buffer.digits),
                lambda *tables: self.tick(*ends.tables, *guard.tables if guard else ()),
            )
            stream.tables, self.unused = [], set()
            while not all(t.hashed or t in F.closed for t in F.tables) or any(copy.varying for copy in F.copies):
                self.tick()
        if F.plan and self.held and not self.is_open:
            import_module("functions.menu.counts").hold(self)

    def serves(self, m):
        """The weights of the others are declared all the same, so that all rooms lay them alike."""
        return m.family not in self.settings.get("without", ())

    def layer(self, i):
        """The families' views of it."""
        own = lambda family: family.lives and i < len(family.own_layers) and family.own_layers[i]
        return list(filter(None, (family.layer(i, own(family) or "") for family in self.families.values())))

    def probe(self, guard, stream, caps):
        if guard:
            sums, old = guard.probe(stream.x, Virtual("caps", caps, self.T) if isinstance(caps, Tensor) else caps)
            self.unused = self.unused.difference(old) | {sums}

    def tick(self, *kept, **uploads):
        """A table waits until all that read it have ticked. Those that were hashed together and have rooms close together.
        If kinds are cut, it also waits for its tick among all kinds, which the budgets count."""
        F = self.F
        tables, weights = ([x for x in xs if x not in F.closed] for xs in (F.tables, F.commitments))
        needed = self.unused.union(kept, self.stream_now.tables, *(t.sources() for t in tables if not t.hashed))
        needed |= (pooled := self.pool.tables()) | self.early(tables, len(self.ticks) + 1)
        later = {t for t in tables if t in needed and not t.hashed}
        needed.update(
            *(rule.reads for rule, _ in F.waiting if rule.reads & later - pooled),
            (t for t in tables if t.hashed and any(t in rule.reads for rule, _ in F.waiting if rule.reads & pooled)),
            (x.commitment for w in self.coming for own in w.values() for x in own.values()),
        )
        fresh = [t for t in tables if t.hashed and not t.fixed]
        self.roots.append({t for t in fresh if t.name.startswith(("start", "layer", "head/head"))})
        needed.update(*(root for root in self.roots if root & needed), self.roots[-1])
        self.ticks.append([w for w in weights if w not in needed])
        due = [t for t in tables if t not in needed or not (t.hashed or t in later)]
        self.count_pages(fresh, [t for t in due if not t.hashed])
        self.ticked |= {t.name: len(self.ticks) for t in due if not t.hashed}
        if (
            F.plan
            and (late := len(self.ticks) - 1 - self.settings["layers"]) >= 0
            and (fewer := self.settings.get("last_pages"))
        ):
            F.engine.fewer_pages = dict(zip((x[0] for x in F.engine.settings.pages), fewer[min(late, len(fewer) - 1)]))
        F.settle(*(a for t in due for a in self.settling.get(t, ())))
        with F.tag("tick"):
            F.tick(*due, open=self.ticks[-1], hash=fresh, **uploads)
        self.deal and self.far_ticks(kept)

    def far_ticks(self, kept):
        """They have pages for one layer, and begin once the group's readers have ticked, also if no layer is far.
        far_pieces has each one's number of pieces. The last takes what else is due, but scores, since the next has the group's q and k."""
        F, c = self.F, self.settings
        others = [t for t in F.tables if not t.hashed and t not in F.closed]
        if self.due and (now := len(self.ticks) + 0.5) not in self.due.values():
            return
        if not ((pieces := self.pool.due(read := set().union(*(t.sources() for t in others)))) or self.due):
            return
        counts = c.get("far_pieces", [1] * self.deal.pieces)
        assert sum(counts) == (len(pieces) or sum(counts)) == self.deal.pieces
        waiting = self.unused.union(kept, self.stream_now.tables, read, self.pool.tables(), *pieces, self.due and self.early(others, now))
        others = [t for t in others if t not in waiting and "/scores" not in t.name]
        for i, n in enumerate(counts):
            tables, pieces = sum(pieces[:n], []) + others * (i == len(counts) - 1), pieces[n:]
            self.ticked |= {t.name: len(self.ticks) + 0.5 for t in tables}
            self.far_pages[i] = self.far_pages.get(i, Counter()) | self.pages_of(tables)
            self.paged.append((f"far{i}", len(self.ticks), tables))
            if not tables:
                continue
            if F.plan and (fewer := c.get("far_pages")) and not self.is_open:
                F.engine.fewer_pages = dict(zip((x[0] for x in F.engine.settings.pages), fewer[i]))
            F.settle(*(a for t in tables for a in self.settling.get(t, ())))
            with F.tag(f"far{i}"):
                F.tick(*tables)
        if F.plan:
            F.engine.fewer_pages = {}

    def early(self, tables, now):
        return {t for t in tables if not t.hashed and t.name.startswith(("start", "layer")) and self.due.get(t.name, 0) > now}

    def pages_of(self, tables):
        pages = Counter()
        for t in (t for t in tables if any(is_roomy(a.size) for a in t.place)):
            pages[int(size(t.along))] += alive(size(t.chunk)) * bool(alive(size(t.along)))
        return pages

    def count_pages(self, *groups):
        for hashed, tables in zip((1, 0), groups):
            pages = self.pages_of(tables)
            self.paged.append((("prescribed", "hashed")[hashed], len(self.ticks), tables))
            for along, n in pages.items():
                self.pages.setdefault(along, [[], []])[hashed].append(n)
        if len(self.ticks) > self.settings["layers"]:
            self.late_pages.append(pages)

    # Weights

    def weight_size(self, w):
        family = w.name.split("/")[1]
        if family in ("ints", "wide"):
            return self.families[family].weight_size(w)
        return (
            1
            if w.name == "head/unused"
            else 2**14 if w.name == "head/lines" else 256 ** int(w.array.buffer.digits) // 2 + 2**16
        )

    def closing_ticks(self):
        """By tensor, after a trial with a commitment for each."""
        left = [w for w in self.F.commitments if w not in self.F.closed]
        return {path: tick for tick, closing in enumerate([*self.ticks, left]) for w in closing for path in w}

    def weights(self, layers):
        """For each layer and family, its tensors by key."""

        def rows_and_columns(key, on, last):
            if not self.is_open:
                i = 0 if VECTORS.fullmatch(key) else len(on) - len(flat(last))
                return on[:i], on[i:]
            fixed = lambda i: size(a for a in on[:i] if a not in self.roomy)
            cuts = [i for i in range(1, len(on) + 1) if fixed(i) % self.F.card.size == 0]
            cuts = cuts or [i for i in range(1, len(on) + 1) if size(on[:i]) % self.F.card.size == 0]
            cuts = [i for i in cuts if on[0].is_card and size(on[i:]) % PLACE == 0] or cuts
            i = next((i for i in cuts if room(on[i:]) <= COLUMNS), cuts[-1])
            return on[:i], on[i:]

        def room(on):
            return int(np.prod([self.roomy.get(a, int(a.size)) for a in on]))

        trees, paths = {}, []
        for i, views in enumerate(layers):
            paths.append(
                {
                    m.family: {key: f"layer{i}/{m.family}/{key}" for _, shapes in m.declared() for key in shapes}
                    for m in views
                }
            )
            for m, kind, key, on in (
                (m, kind, key, on) for m in views for kind, shapes in m.declared() for key, on in shapes.items()
            ):
                path, (rows, columns) = paths[i][m.family][key], rows_and_columns(key, kind.owned(on), on[-1])
                tree = (
                    path
                    if not self.closes
                    else "small" if VECTORS.fullmatch(key) else f"tree{max(self.closes[path] // LAYERS_A_TREE, 1):02}"
                )
                trees.setdefault(tree, {})[path] = rows, columns, m.digits(key)
        made = {path: w for name in sorted(trees) for path, w in self.F.weights(name, trees[name]).items()}
        return [
            {family: {key: made[path] for key, path in own.items()} for family, own in layer.items()} for layer in paths
        ]

    def save_memory(self):
        """How the prover makes a store again depends on the model."""
        F, [m] = self.F, [m for m in self.owners if m.lives]
        for s in self.streams:
            with F.program.recipe(3):
                unpack(F.program, Virtual("x", m.forms(s.table.code)[0], s.x.axes, s.x.array))
            with F.program.recipe(1.1 if m.family == "super" else 3, m.family == "wide"):
                if m.family == "super":
                    F.program.call("super_features", {}, {"value": s.table.planes}, {"features": s.features.array})
                else:
                    m.features_again(s.table, s.features, "outer")
        for a in self.remade:
            with F.program.recipe(3, getattr(a, "further", 0)):
                a.unpack()
        if self.deal:  # Much waits for the far ticks. Large weights may come twice, as in plan/long/own.py.
            p, p.stubborn = F.program, True
            for line in (line for line in p.lines if line.writes and int(line.writes[0].n or 0) >> (12 if p.toy else 27)):
                if line.op == "values" and line.writes[0].name.startswith("values.") and "lazy" not in line.fields:
                    p.recipes[line.writes[0]] = line, 3
                elif line.fields.get("name") == "fetch" and not line.fields.get("late"):
                    p.recipes[line.writes[0]] = line, FETCH_COST
        F.save_memory(1e9 * self.settings["room"])


def lineup(c):
    further = c["usual"].keys()
    cells = f" cells {text(cells_of(c['ints']['layers'][0]['exp'], True))}" if in_cells(c["ints"]) else ""
    if "host" not in c:  # a toy's, whose function the kernel's side doesn't know
        return f"menu{cells}\n"
    form = f" {'far' if 'join' in c else 'made'} {' '.join(map(str, c['host']))}"
    form += " ".join(map(str, [" kinds", c["layers"], *classes.laid(c)])) if "cut" in c else ""
    form += required.word(c) + " lines " * bool(lines := narrow.lines(c)) + ";".join(narrow.printed(x).replace(" ", "~") for x in lines)
    return "menu" + " plus" * ("gained" in further) + form + cells + "\n"


def digest_of(settings, model=None):
    """What the weights' frame names. An open program names its model."""
    public = json.dumps(classes.named(settings) | {"model": model}, sort_keys=True)
    public += repr([classes.formats(settings), classes.UNIT, classes.LEAST_M, WIDTH, LIMB])
    if "join" in settings:
        public += repr([classes.WARMTH, WARMTH_BITS, classes.quick.VERY_LONGEST, far_super.STEP, far_super.BOUND, far_super.joined(settings["join"])])
        public += repr(classes.spelled([Lower(x) for x in (classes.quick.DECAY, classes.quick.WEIGHT)]))
    return blake2b(public.encode(), digest_size=32).hexdigest()


def traced(key, model, known={}):
    """The ticks that close tensors, and those of tables. They don't depend on the model, but in an open program."""
    if key not in known:
        settings, is_open = json.loads(key)
        known[key] = (menu := Menu(settings, model, bool(is_open), trial=True, plan=False)).closing_ticks(), menu.ticked
    return known[key]


def paged(settings):
    """Pages are listed for all tokens and for all spans, with or without their places. last_pages has fewer for the ticks after the layers."""
    tokens = settings["slots"] * settings["positions"]
    pages = tuple((*[along][len(x) - 2 :], *x) for along, x in zip((tokens, tokens // 32), settings.get("pages", ())))
    return (
        {"rooms": True, "tiled": True, "words": settings["words"], "read_at_join": "chunks" in settings}
        | settings.get("engine", {})
        | ({"pages": pages} if pages else {})
    )


def pages_for(settings, *models):
    """The fewest that serve these models."""
    needs = [Menu(settings, model, trial=True, plan=False).pages for model in models]
    return [
        [along, *(max(max(need[along][hashed], default=0) for need in needs) for hashed in range(2))]
        for along in sorted(needs[0], reverse=True)
    ]


def far_pages_for(settings, *models):
    """The same for each far tick of a group."""
    tokens = settings["slots"] * settings["positions"]
    needs = [Menu(settings, model, trial=True, plan=False).far_pages for model in models]
    return [[max(need[i][along] for need in needs) for along in (tokens, tokens // 32)] for i in sorted(needs[0])]


def tiles_for(settings, options, *models):
    """The same for each tree's rows of tiles."""
    rows = {}
    for model in models:
        F = Menu(settings | {"tiles": {}}, model, steps=False, **options | {"index_lines": ()}).F
        for w in (w for w in F.commitments if w.name != "safeguard"):
            own = rows.setdefault(w.name, {bits: 1 for bits, _ in F.engine.settings.tiles})
            own |= {r.bits: max(own[r.bits], alive(r.rows)) for r in w.long_rows.regions if r.bits}
    return {name: list(own.items()) for name, own in rows.items()}


def engine(toy):
    own = {
        "widest_rider": 256,
        "running_width": PLACE,
        "byte_price": 57_000,
        "together": False,
        "thrifty": True,
        "slopes": 2**26,
        "tiles": ((12, None), (8, None)),
    }
    return ENGINE | own | (TOY | {"weight_rate_bits": 1, "weight_tails": 256} if toy else {})


def planned(once, settings, options, model, path, names_only=False, held=True):
    path.parent.mkdir(parents=True, exist_ok=True)
    (mark := Path(f"{path}.outside")).unlink(missing_ok=True)
    if once and "pattern" in settings and model["ends"] == classes.NO_ENDS["ends"]:
        mark.touch()  # A sample needn't be a member of the spec (plan/audit/words.py).
    (refused := Path(f"{path}.refused")).unlink(missing_ok=True)
    if once and not classes.serves(settings, model["family"]):
        refused.touch()
    F = (
        once(settings, model, path.with_name("proof.jsonl"), **options) if once else Menu(settings, model, held=held or not names_only, **options)
    ).F
    if names_only:
        F.finish()
        gc.freeze()
        Path(f"{path}.share").write_text(str(F.program.told.share))
        F.program.told.write(path, [name for name, mask in Mask.made.items() if not mask.unit], apart=True)
        return F
    F.finish(path, setup=None if once else path.with_name("setup.jsonl"))
    if mark.exists() and options.get("moves") and not (options.get("follows") or narrow.is_loose(settings)):  # Lean's check of hiding starts from a member.
        from functions.menu.crowd import least_line

        Path(f"{path}.sample").write_text(f"0 sample {'~'.join(least_line(settings).split())} 0 0\n")
    gc.freeze()  # So the process ends at once.
    return F


def elsewhere(settings, options, model, path):
    """A room has no program for a model that it doesn't serve. Other rooms give all words, and if the plan has none (WORDS), a first pass does."""
    if os.environ.get("WORDS"):
        served, words = classes.serves(settings, model["family"]), Words(like=options.pop("follows"))
        home = classes.in_room(settings, classes.longest(settings)) if served else classes.in_one_slot(settings)
        [os.environ.pop(key, None) for key in ("TAPE", "COMMON")]
        told = planned(None, home, options | home.pop("engine", {}) | {"index_lines": (), "laid": False}, model, path.with_name("found"), True, held=False).program.told
        for name, (_, _, limits, *form) in told.at.items():
            if served or name in words.like and not name.startswith("pages"):
                words.add(name, told.runs[name], limits)
                words.at[name] += tuple(form)
        words.axes = {name: x for name, x in told.axes.items() if name in words.like}
        words.write(path.with_name("elsewhere"))


def main(once=None):
    parser = argparse.ArgumentParser()
    for name in "name", "weights", "out":
        parser.add_argument(name, type=Path)
    for flag in "open", "toy", "words":
        parser.add_argument(f"--{flag}", action="store_true")
    parser.add_argument("--sample", type=int)
    parser.add_argument(
        "--set", type=json.loads, default={}, help="settings of the class, and under 'engine' the engine's"
    )
    o = parser.parse_args()
    gc.disable()  # Nearly all that a plan makes stays alive.
    os.environ.setdefault("PEAK", "30e9" if once else "46e9")
    more, name = o.set.pop("engine", {}), "ranges.jsonl" if once else "proof.jsonl"
    given = classes.listed(o.name) | o.set
    "layers" in o.set and given.pop("pattern", None)  # Tests cut classes short of their texts.
    settings = classes.in_room(given, classes.farthest(given) if once and "join" in given else None)
    if "chunks" in settings:  # Such a room goes by its requests' length, and fixes its slots.
        o.set = {key: x for key, x in o.set.items() if key not in ("positions", "slots", "packed")}
    settings |= o.set
    settings["positions"] <= 8192 or sys.exit("A slot of a class holds at most 8,192 positions.")
    assert settings["slots"] > 1 or o.open, "a kind's switch lies on the slots"
    options = engine(o.toy) | settings.pop("engine", {}) | more | {"toy": o.toy}
    found = o.out.parent / name if "lengths" in settings else o.out / name  # by plan/members.py
    if Path(f"{found}.grounds").exists() and not (once or o.open or o.words or options.get("follows")):
        options["words_of"] = found
    if "lengths" in settings and once and not o.toy:  # One round tests the labels of all rooms.
        options["work"] = options.get("work", Settings.work) + 1
    options["position_bits"] += settings["layers"] > 48  # More stages add more errors.
    plan = partial(planned, once, settings, options | ({} if once else {"is_open": o.open}))
    if o.sample is not None:
        with open(os.dup(1), "wb") as found:
            os.dup2(2, 1)  # Nothing else goes there.
            model = [*classes.samples(settings)][o.sample]
            shut = classes.shut_out(settings, model) and not once
            if os.environ.get("WORDS") or shut and model["settings"]["layers"][1:]:  # No rule would read its streams.
                return pickle.dump(elsewhere(settings, options, model, o.out / name), found)
            F = plan(model, o.out / name)
            if shut:  # It is planned for the audit, and lacks its family's words.
                Path(f"{o.out / name}.shut").touch()
            return pickle.dump((F.found, resting(F)), found)
    if (
        (own := o.weights / "model.json").exists()
        and options.get("moves")
        and not (o.toy or o.open or options.get("follows"))
    ):
        sys.exit("A class's schedule is planned from its first sample, since it could show the model.")
    model = json.loads(own.read_text()) if own.exists() else next(classes.samples(settings))
    if o.words:  # A first pass finds a room's words.
        return planned(None, settings, options | {"index_lines": ()}, model, o.out / "found", True)
    if classes.shut_out(settings, model) and not once:
        return elsewhere(settings, options, model, o.out / name)
    print(plan(model, o.out / name).report())


if __name__ == "__main__":
    main()
