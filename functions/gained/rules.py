# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Layers with norms on their outputs, on q, k and v, as kinds of the menu (FUNCTION.md)."""

from functools import partial
from types import SimpleNamespace

import numpy as np

from functions.gained.format import *
from functions.gained.gadgets import Falling, Held, Nearest, Under
from functions.menu.folded import tiles
from functions.menu.hybrid import Hybrid
from functions.menu.kinds import Family
from functions.super.gadgets import Shift, Step
from functions.super.recipes import Part
from functions.super.rules import Super
from plan.function import axes
from plan.rooms import roomy
from plan.tensors import Axis, size


def hadamard(n):
    return np.array([[(-1) ** (i & j).bit_count() for j in range(n)] for i in range(n)])


def angles(frequencies, positions):
    """Cosines and sines on (position, pair)."""
    return [np.rint(AMPLITUDE * f(np.outer(range(positions), frequencies))).astype(int) for f in (np.cos, np.sin)]


class Window:
    """The folded triangle, as far as a layer looks back. past[d] hides the spans from d back, and a part of the one before."""

    def __init__(self, m):
        F, spans = m.F, m.span.size
        self.row, self.fold = m.menu.folded.row, m.fold
        queries, keys, spare = (x[:, : int(self.fold.size)] for x in tiles(spans))
        self.tile, past = (self.row, self.fold), m.past()
        self.tiles, self.rows = F.map(self.tile, (m.span, m.keyspan), queries * spans + keys), F.map(
            self.tile, m.span, queries
        )
        apart, [distance] = np.maximum(queries - keys, 0), past.axes
        own, upper = 1 * (queries == keys), F.public((m.pos, m.key), np.triu(np.ones((32, 32), int), 1))
        if m.is_open:
            at = lambda d: (d > 0) * past.data[np.maximum(d, 0)]
            self.later = upper * F.public(self.tile, own + at(apart - 1) - at(apart)) + F.public(
                self.tile, np.maximum(at(apart), spare)
            )
        else:
            at = lambda d: F.public(self.tile, 1 * (d > 0)) * (F.map(self.tile, distance, np.maximum(d, 0)) * past).sum(
                distance
            )
            self.later = (
                upper * (F.public(self.tile, own) + at(apart - 1) - at(apart))
                + at(apart)
                + F.public(self.tile, 1 * spare)
            )  # A spare tile has d = 0.
        if m.layout:
            foreign = m.layout.once(
                (self.tiles * m.layout.unseen(m.keyspan)).sum(m.span, m.keyspan), (*m.layout.spans[:2], self.tile)
            )
            self.later += foreign - foreign * self.later
        self.args = {"folds": self.fold.size} | {
            key: m.own.get(key, 0) for key in ("window", "queries", "key_heads", "parts")
        }


class Gained(Family):
    PARTS, HEAD_BYTES = [], (1, 0, 0)
    table, wide, words, earlier, coded = Hybrid.table, Super.wide, Super.words, Super.earlier, Hybrid.coded

    def __init__(self, menu, config):
        """'config' is the model's, if it is of this family."""
        self.join(menu, "gained")
        self.config, self.layout = config, menu.layout
        self.own_layers = config["layers"] if config else []
        self.pair, self.other, self.kind, self.low, self.lane = axes(
            pair=2, other=2, gained_kind=2, gained_entry=PART // 64, gained_lane=32
        )
        self.grain = menu.settings.get("parts", 1)  # Heads come in so many parts.
        assert menu.rooms["parts"] * PART <= 512, "longer heads pass the bound on scores"
        self.part, self.within = Axis("gained_parts", menu.rooms["parts"] // self.grain), (
            Axis("gained_within", self.grain),
        ) * (self.grain > 1)
        self.name, own_span = "model", Axis("span", self.span.size)
        on, tables = (self.kind, own_span, self.pos, self.part, *self.within, self.low, self.lane), [None, None]
        if config:
            padded = [np.pad(x, (0, menu.rooms["parts"] * PART // 2 - len(x))) for x in config["frequencies"]]
            tables = np.stack([angles(x, size(self.position)) for x in padded], 1)
        self.angles = [self.fitted(name, x, on) for name, x in zip(("cos", "sin"), tables)]
        self.count = self.fitted("count", config and config["count"])

    def fitted(self, name, data, on=()):
        key, limits = f"{self.name}/gained/{name}", WORDS[name.split("/")[-1]]
        if self.is_open:
            value = self.F.public(on, data) if on else data
            return value if name in ("count", "past") else self.menu.shown(key, value, on, limits)
        return self.menu.told(key, on, data if self.lives else None, limits)

    @staticmethod
    def switches(layer):
        return {"block": bool(layer)}

    def layer(self, i, own):
        m = self.kinds(f"layer{i}", self.switches(own))["block"]
        if m:
            axis = lambda name, key, grain=1: m.axis(
                f"gained_{name}" + m.is_open * str(own and own[key]),
                key,
                grain,
                f"layer{i}/gained/{key}",
                own[key] if own else 0,
            )
            m.own, m.query, m.heads, m.part = (
                own or {},
                axis("query", "queries"),
                (axis("head0", "key_heads", 4), *axes(head1=2, head2=2)),
                axis("part", "parts", self.grain),
            )
            m.C, m.N = (m.part, *m.within, m.pair, m.low, m.lane), (
                axis("gained_n0", "dense", 256),
                *axes(gained_n1=2, gained_n2=4, gained_n3=32),
            )
            room, window = self.span.size // 2 + 1, m.own.get("window", 0)
            assert window % 32 == 0
            live = min(window // 32 + 1 if window else room, room) * m.lives
            m.fold = (
                Axis("fold" + str(live) * (live < room), live)
                if m.is_open
                else Axis("fold", roomy(f"layer{i}/gained/folds", room, live))
            )
            self.menu.roomy[m.fold] = room
            m.Q, m.K = (m.query, *m.heads, *m.C), (*m.heads, *m.C)
        return m

    def declared(self):
        D, outer, inner = self.D, (self.three, *self.D), (self.two, *self.D)
        yield self, dict(
            q=(self.Q, outer),
            k=(self.K, outer),
            v=(self.K, outer),
            o=(D, self.Q),
            gate=(self.N, inner),
            up=(self.N, inner),
            down=(D, self.N),
            q_scale=self.Q,
            k_scale=self.K,
            v_scale=self.K,
            gate_scale=self.N,
        )

    def digits(self, key):
        return WEIGHTS[key].digits

    def forms(self, code):
        return code - STREAM.middle, self.coded(code, self.three, OUTER_CODE)

    def calling(self, call, w=(), keys="", args=None, late=False, **reads):
        own = {"w_" + key: w[key] for key in keys.split()}
        return self.F.calling(
            call,
            f"{self.name}/{call}",
            (args or {}) | {"slots": self.slot.size},
            late=late,
            family="gained",
            **own,
            **reads,
        )

    def word(self, name, on=()):
        return self.fitted(name, self.own.get(name), on)

    def told(self, names):
        """Words for a call. Single numbers go as text, since they may pass 64 bits."""
        return {name: x if isinstance(x := self.own.get(name, 0), list) else str(x) for name in names.split()}

    def past(self):
        spans = self.span.size
        return self.fitted(
            "past", 1 * (np.arange(spans) >= (self.own.get("window", 0) // 32 or spans)), Axis("distance", spans)
        )

    def pick(self):
        """Of the two tables of angles."""
        return self.fitted("angles", np.eye(2, dtype=int)[self.own.get("angles", 0)], self.kind)

    # The stream

    def turn(self, a):
        """H a."""
        for own in self.D[-4:-1], self.D[-1:]:
            other = tuple(Axis(f"other_{axis}", axis.size) for axis in own)
            a = (self.F.public((own, other), hadamard(size(own))) * a.at({own: other})).sum(other)
        return a

    def turned(self, name, x):
        return self.F.store(name, self.turn(x), (self.T, self.D), TURNED)

    def cut(self, parts, table, x, features):
        """The row is the sum of factor x part. Each factor is scaled and rounded by itself. Returns the step."""
        F, D, shift = self.F, self.D, CUT.shift
        t = self.wide("rest", D, {"rest": shift, "box": STREAM})
        row, root = t.store("row", sum(factor * part for factor, part, _ in parts.values()), CUT.size), self.words(
            "root", (), Step(CUT, self.count)
        )
        F.known(row * row, 2**113 * size(D))
        F.known((row * row).sum(D), 2**113 * size(D))
        row.brief, root.rule, scaled = True, partial(F.rule, by=t.table), 0
        F.settle(row)
        whole, step = root((row * row).sum(D))
        for name, (factor, part, bits) in parts.items():
            new = self.words(name, (), Nearest(bits + RESCALE + 1, CUT.top + 1))(2**RESCALE * factor, whole) * part
            F.known(new, 2 ** (CUT.size + RESCALE + 1))
            scaled += new
        scaled, v = self.turn(scaled) + 2**shift // 2, Part(F, table, {"code": STREAM.bits})
        F.writes |= {"value": table, "out": x, "features": features}
        t.lay(lambda a: {"rest": a % 2**shift, "box": a >> shift}, scaled)
        v.lay(lambda a: {"code": STREAM.code(a >> shift)}, scaled)
        for a in x, features:
            F.steps.append((a.array, False, a.axes, [a.definition], lambda x: x))
        t.rule(2**shift * self.local(x) + (t.rest + 2**shift * t.box(v.code)) - scaled)
        return SimpleNamespace(
            step=step, note=F.note("step", self.T, step, bits=39), cap=root.step[-1], table=root.table, rest=t.table
        )

    def added(self, key, old, turned, update, w, on, *into):
        """The cut of the old stream and the normed update, each with its gains."""
        F, D = self.F, self.D
        y = F.store("sums", (update * w[key]).sum(on), (self.T, D), UPDATE)
        F.known(y, 2**UPDATE)  # by the lengths of the lines and the input
        F.known(squares := (self.word(key + "/weight", D) * y * y).sum(D), TOTAL_WEIGHT * 4**UPDATE)
        words = self.words("length", (), {"root": LENGTH, "quiet": Under(LOUD, LENGTH.bits)})
        words.root.rule = (rules := []).append
        length = words.root(squares + self.word(key + "/epsilon"))
        factor = self.words("factor", (), Nearest(GROWTH, LENGTH.bits))(
            self.word(key + "/target") * words.quiet(length - 1), length
        )
        made = self.cut(
            {
                "kept": (old.step, self.word(key + "/keep", D) * turned, CUT.cap + 1),
                "added": (factor, self.word(key + "/gain", D) * y, GROWTH),
            },
            *into,
        )
        self.ends_with(made.rest, y, *rules)
        for table in made.rest, *self.next_tick:  # The rest's copy reads it too.
            self.ends_with(table, turned)
        return made

    def true_factor(self, turned, bits, by=None):
        """What brings the stream to the model's own norm."""
        root = self.words("true_root", (), TRUE_LENGTH)
        root.rule = partial(self.F.rule, by=by)
        length = root((self.word("true_weight", self.D) * turned * turned).sum(self.D))
        t = self.words(
            "true", (), {"ratio": Nearest(TRUE_TARGET + 1, TRUE_LENGTH.bits), "held": Held(bits, TRUE_TARGET + 1)}
        )
        factor = t.held(t.ratio(self.word("true_target"), length))
        return factor, self.F.note("true_note", self.T, factor, bits=15)

    def features_again(self, table, features, code):
        self.F.program.call(
            "gained_features",
            {"code": code, "width": size(self.D)},
            {"value": table.planes},
            {"features": features.array},
        )

    def leave(self, made, into):
        into.gained = made
        into.caps += made.cap
        into.tables.append(made.table)

    def start(self, given, into):
        self.own = self.config or {}
        with self.calling("start", args=self.told("lift"), first=given):
            self.leave(
                self.cut({"added": (self.word("lift"), self.local(given), LIFT)}, into.table, into.x, into.features),
                into,
            )

    def head_input(self, stream):
        """Returns what the head reads."""
        self.own, self.name, x = self.config or {}, "head", self.local(stream.x)
        with self.calling("head", args=self.told("true_target true_weight"), x=stream.x):
            factor, _ = self.true_factor(self.turned("turned", x), HEAD_FACTOR)
            return self.wide("table", self.D, Shift(HEAD_SHIFT))("out", factor * x, 15)

    # A layer

    def block(self, stream, w, into):
        F, D, old = self.F, self.D, stream.gained
        old = SimpleNamespace(step=self.local(old.step), note=old.note)
        with F.tag("attention"):
            o = self.attend(*self.project(self.local(stream.features), w))
            table = F.table(
                f"{self.name}/gained/middle", (self.token, D[0]), D[1:-1], D[-1], {"code": STREAM.bits}, D[0], True, 8
            )
            x = F.stored(f"{self.name}/gained/x", table.code - STREAM.middle, (self.T, D), 2)
            features = F.stored(
                f"{self.name}/gained/features", self.coded(table.code, self.two, INNER_CODE), (self.T, self.two, D), 1
            )
            with self.calling(
                "mixed",
                w,
                "o",
                self.told("o/keep o/gain o/weight o/epsilon o/target true_target true_weight"),
                x=stream.x,
                old_step=old.note,
                o=o,
            ):
                middle = self.added(
                    "o", old, self.turned("old", self.local(stream.x)), o, w, self.Q, table, x, features
                )
                turned = self.turned("turned", x)
                factor, note = self.true_factor(turned, FACTOR, middle.rest)
            into.caps += middle.cap
            features.unpack = partial(self.features_again, table, features, "inner")
            self.menu.remade += [features] * self.lives
        with F.tag("neurons"):
            h = self.neurons(x, features, factor, note, w)
            with self.calling(
                "ended",
                w,
                "down",
                self.told("down/keep down/gain down/weight down/epsilon down/target"),
                turned=turned,
                old_step=middle.note,
                h=h,
            ):
                self.leave(self.added("down", middle, turned, h, w, self.N, into.table, into.x, into.features), into)

    def ends_with(self, table, sums, *rules):
        """The store needn't outlast the table's tick. These rules read it."""
        sums.brief = True
        self.menu.settling.setdefault(table, []).append(sums)
        for rule in rules:
            self.F.rule(rule, by=table)

    def sums(self, name, features, w):
        on = [a for a in w[name].axes if a not in features.axes]
        scale, bits = w.get(name + "_scale", 1), SUM + {"gate": GATE_SCALE, "up": 0}.get(name, HEAD_SCALE)
        made = self.F.store(
            name + "_sums",
            scale * (features * w[name]).sum([a for a in w[name].axes if a in features.axes]),
            (self.T, on),
            bits,
        )
        self.F.known(made, 2**bits)  # by the lengths of the lines and the features
        return made

    def project(self, features, w):
        F, made, rules, pick = self.F, {}, {}, self.pick()
        with self.calling(
            "project",
            w,
            "q k v q_scale k_scale v_scale",
            self.told("q/head_weight k/head_weight v/head_weight"),
            features=features,
        ):
            for name, heads in ("q", (self.query, *self.heads)), ("k", self.heads), ("v", self.heads):
                target, y = TARGETS[name], self.sums(name, features, w)
                t = self.words(
                    name + "_words",
                    heads,
                    {"root": HEAD_LENGTH, "ratio": Nearest(target.bit_length() + 1, HEAD_LENGTH.bits)},
                )
                t.root.rule = rules.setdefault(name, []).append
                factor = t.ratio(target, t.root((self.word(name + "/head_weight", self.C) * y * y).sum(self.C)))
                F.note(name + "_note", (self.T, heads), factor, bits=47)
                made[name] = y, factor
            reads = {role: x for role, x in F.writes.items() if role.endswith(("sums", "note"))}
        cos, sin = (self.narrow((pick * x).sum(self.kind)) for x in self.angles)
        cos, sin = (self.layout.by_position(x) if self.layout else x for x in (cos, sin))
        swap = F.public((self.pair, self.other), [[0, -1], [1, 0]])

        def normed(name):
            y, factor = made[name]
            return factor * (
                y if name == "v" else cos * y + sin * (swap * y.at({self.pair: self.other})).sum(self.other)
            )

        with self.calling(
            "normed",
            args={"angles": self.own.get("angles", 0)},
            late=True,
            **reads,
            **self.listed,
            **{"depth": self.layout.depth} if self.layout else {},
        ):
            s, t = self.wide("queries", self.Q, Shift(Q_SHIFT)), self.wide(
                "keys", self.K, {"k": Shift(K_SHIFT), "v": Shift(V_SHIFT)}
            )
            q, k, v = s("q", normed("q"), 13), t.k("k", normed("k"), 13), t.v("v", normed("v"), 13)
        for name, a, table in zip("qkv", (q, k, v), (s.table, t.table, t.table)):
            F.known(a, 2**13)  # by the least weight
            self.ends_with(table, made[name][0], *rules[name])
        return q, k, v

    def narrow(self, a):
        """From all parts of a head to the layer's."""
        every = next(x for x in a.axes if x == "gained_parts")
        return (self.F.map(self.part, every, range(self.part.size)) * a).sum(every)

    def attend(self, q, k, v):
        """As in functions/super/attention.py."""
        F, heads, key, falling = self.F, (self.query, *self.heads), self.key, Falling(GAP, STEP)
        band, bits = Window(self), position_bits({"positions": size(self.position)})
        scores, floor, ceiling = (q * self.earlier(k)).sum(self.C), 1 - 2 ** (GAP - 1), 2**GAP - 1 + falling.OUT
        F.known(scores, LONGEST**2)  # by the least weight
        average = AVERAGE + bits
        seen, args = (band.tiles * (1 - band.later)).sum(band.tile), band.args
        chunk = band.fold, self.query, self.heads[0]
        place = self.slot, band.row, self.pos, chunk

        def gaps(top):
            top = (band.rows * (top - ceiling)).sum(self.span)
            return ceiling + floor + top - band.later * top - (band.tiles * scores).sum(self.span, self.keyspan)

        def mixed(weights, values):
            return (band.tiles * weights * values).sum(band.tile, self.keys)

        with self.calling("tops", args=args, q=q, k=k, **self.listed):
            tops = F.note(
                "tops",
                (self.T, heads),
                scores - floor,
                seen,
                over=self.keys,
                fill=lambda score, seen: (score * seen).max((-2, -1)),
            )
        with self.calling("scores", args=args, late=True, q=q, k=k, tops=tops, **self.listed):
            table = F.part("table", falling, place, self.heads[1:], key, chunk, spare=5)
            table.lay(falling.fill, gaps(tops))
            gap, at_top, weights = table()
        with self.calling("attend", args=args, q=q, k=k, v=v, tops=tops, **self.listed):
            early = F.note("weights", table.table.axes, gaps(tops), fill=falling.weight, bits=FALL_BITS)
            del F.writes["weights"]  # A prover lays them out as it likes.
            t = self.words(
                "words", heads, {"top": GAP, "ties": bits, "ratio": Nearest(average - FALL_BITS + 2, FALL_BITS + bits)}
            )
            t.lay(lambda top: {"top": top}, tops)
            t.lay(
                lambda gap: {"ties": (gap == 1).sum((-2, -1)) - 1},
                (band.tiles * (1 - band.later) * (gaps(tops) + 1)).sum(band.tile),
                over=self.keys,
            )
            table.rule(gaps(t.top) - gap)
            t.rule((band.rows * at_top).sum(band.tile, key) - 1 - t.ties)
            r, one = t.ratio, 2 ** (average + 1)  # the nearest integer to 2^average over the weights' total
            r.lay(
                lambda n: {
                    "quotient": (one + n) // (2 * n),
                    "rest": (one + n) % (2 * n),
                    "room": 2 * n - 1 - (one + n) % (2 * n),
                },
                mixed(early, 1),
            )
            t.rule(2 * mixed(weights, 1) - (twice := r.rest + r.room + 1))
            t.rule(2 * (r.quotient * twice + r.rest - one) - twice)
            factors = F.note("factors", (self.T, heads), r.quotient)
            sums = F.store(
                "sums", mixed(weights, self.earlier(v)), q.axes, FALL_BITS + bits + 13, mixed(early, self.earlier(v))
            )
        with self.calling("average", late=True, sums=sums, factors=factors):
            self.next_tick = [(t := self.wide("table", self.Q, Shift(average - FINER))).table]
            return t("o", r.quotient * sums, 15)

    def neurons(self, x, features, factor, note, w):
        cut, times = SHARE + STREAM.bits - INNER, factor[SHARE:] + 1
        with self.calling("gates", w, "gate up gate_scale", features=features, x=x.array, factor=note):
            scaled = self.words("share", (), Nearest(SHARE + 1, FACTOR - SHARE + 1))(factor, times) * x + (
                STREAM.middle << SHARE
            )
            t = self.wide("input", self.D, {"rest": cut, "code": INNER})
            t.lay(lambda a: {"rest": a % 2**cut, "code": a >> cut}, scaled)
            t.rule(t.rest + 2**cut * t.code - scaled)
            shared = self.F.store("shared", self.coded(t.code, self.two, INNER_CODE), (self.T, self.two, self.D), 7)
            gate, up = self.sums("gate", shared, w), self.sums("up", features, w)
        with self.calling("neurons", late=True, gate=gate, up=up, factor=note):
            t = self.wide("table", self.N, {"gate": GATES["gelu"], "h": Shift(H_SHIFT)})
            self.ends_with(t.table, gate)
            self.ends_with(t.table, up)
            self.next_tick = [t.table]
            return t.h("h", t.gate(times * gate) * up, 23)
