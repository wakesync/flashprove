# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Super's blocks (functions/super) as kinds of the menu: state space, attention, and experts on a latent row. See FUNCTION.md."""

from functools import partial
from math import gcd
from types import SimpleNamespace

import numpy as np

from functions.menu.kinds import Family
from functions.menu.scan_far import Far, closer_by
from functions.super.format import *
from functions.super.gadgets import Divide, Step
from functions.super.recipes import Part, planes_of
from functions.super.rules import Super
from functions.super.scan import Scan
from plan.function import axes
from plan.tensors import Virtual, flat, size

POINTS = {"start": START, "group": LENGTH_UNIT}  # Other cuts have their epsilons among the weights.
MIXERS = {"narrow": "N", "wide": "M"}
GRAIN = 256  # of an expert's neurons; with 384 they fill their places
MOST_EPSILON = 2**12  # An epsilon is at most one over this.


def epsilons(config):
    """The model's words: how many entries the rows have, and so many times epsilon in each cut's units."""
    c, inverse = config, config.get("epsilon", EPSILON)
    counts = c["width"], CHANNELS * c["heads"] // c["groups"]
    own = {"start": "start_epsilon" in c and c["start_epsilon"][0] + (c["start_epsilon"][1] << 48), "group": c.get("group_epsilon")}
    return {name: (n, own[name] if name + "_epsilon" in c else (n << 2 * point) // inverse) for (name, point), n in zip(POINTS.items(), counts)}


def epsilon_bits(name):
    return 14 + 2 * POINTS[name] - MOST_EPSILON.bit_length()


def epsilon_range(name):
    return 4 ** (INVERSE - INVERSE_BITS) * (name == "group"), 2 ** epsilon_bits(name) - 1


class Hybrid(Family, Far, Super):
    PARTS = [
        ("layer", "state_space", "through"),
        ("state_space", *MIXERS),
        ("layer", "attention", "experts"),
        ("experts", "two_bytes", "three_bytes"),
    ]
    HEAD_BYTES = 1, 1, 1

    def __init__(self, menu, config):
        """'config' is the model's, if it is of this family."""
        self.join(menu, "super")
        F, axis = self.F, self.axis
        n = size(self.position)
        self.config = {"positions": n, "long": n >= menu.settings.get("long", n + 1)}  # The setting is for toys.
        self.layout, self.W, self.chunks = menu.layout, (self.three, *self.D), menu.deal.n if menu.deal else 1
        self.own_layers, self.epsilons = menu.sizes["kinds"], config and epsilons(config)
        self.shift, self.closer = START - EMBEDDING, closer_by(menu.settings.get("join", {}))

        self.tap, self.side, self.strand = axes(tap=TAPS, side=2, strand=5)
        self.group, self.channels, self.states = (
            axis("group", "groups"),
            axes(channel0=CHANNELS // 32, channel1=32),
            axes(state0=STATES // 64, state1=2, state2=32),
        )
        self.heads = self.group, axis("member0", "members", 2), axes(member1=2)
        self.recent = self.looking_back(np.arange(TAPS)[::-1, None], self.tap)
        X, BC, D, W = (self.heads, self.channels), (self.group, self.side, self.states), self.D, self.W
        mixer = dict(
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

        self.key_head, self.C = axis("key_head", "key_heads"), axes(entry0=HEAD // 32, entry1=32)
        self.queries = axis("query0", "queries", 4), axes(query1=4), self.key_head
        self.triangle = menu.folded
        Q, K = (self.queries, self.C), (self.key_head, self.C)

        self.pick, self.owner, self.home = axis("pick", "picks"), F.another_card("owner"), axes(home=F.card.size)
        self.E = E = self.home, axis("expert", "experts", F.card.size)
        room = menu.rooms["latent"]
        assert not self.lives or config["latent"] == room
        self.L = L = axes(quarter0=2, quarter1=2), *flat(
            axes(**{f"latent{i}": 2 for i in range(1, (room // 128).bit_length())}, latent=32)
        )
        grain, parted = menu.settings.get("grain", GRAIN), 1 + ("columns" in menu.settings)
        self.N, self.S = (axis("m0", "neurons", grain), *axes(m1=grain // 128, m2=4, m3=32)), (
            *self.in_parts("s0", "shared", 256)[:parted],
            *axes(s1=8, s2=32),
        )
        self.hashes_totals = menu.settings.get("hashes_totals", True)
        own = self.owner, E[1]
        self.shapes = {
            "state_space": mixer,
            "attention": dict(q=(Q, W), k=(K, D), v=(K, D), o=(D, Q)),
            "experts": dict(
                router=(E, D),
                router_scale=E,
                bonus=E,
                expert_scale=E,
                latent=(L, D),
                grade=(own, self.N),
                down=(own, self.strand, L[1:], self.N),
                routed_out=(D, L),
                shared_up=(self.S, W),
                shared_down=(D, self.S),
                shared_down_scale=D,
            ),
        }
        self.shapes |= {name: {LAST[kind]: (D, X)} for name, kind in MIXERS.items()}
        menu.roomy |= {} if self.is_open else {"eighth": 8}
        for name, kind in (MIXERS | {"attention": "*", "experts": "E"}).items():
            self.shapes[name] |= {LAST[kind] + word: (axes(eighth=8),) for word in WORDS}

    @staticmethod
    def switches(form):
        """For a layer's blocks, such as "ME"."""
        return {
            "layer": form,
            "state_space": form[:1] in ENDS,
            "through": form and form[0] not in ENDS,
            "narrow": "N" in form,
            "wide": "M" in form,
            "attention": "*" in form,
            "experts": "E" in form or "F" in form,
            "two_bytes": "E" in form,
            "three_bytes": "F" in form,
        }

    def layer(self, i, form):
        views = self.kinds(f"layer{i}", self.switches(form))
        for name, m in ((name, m) for name, m in views.items() if m):
            m.views, m.kind = views, (MIXERS | {"attention": "*"}).get(name, "F" if "F" in form else "E")
            m.byte = self.axis("byte", "bytes", 1, f"layer{i}/bytes", ("E" in form) * 2 + ("F" in form) * 3)
        return views["layer"]

    def declared(self):
        for kind in self.shapes:
            if m := self.views[kind]:
                yield m, self.shapes[kind] | (
                    {"up": (self.owner, self.E[1], self.N, self.byte, self.L)} if kind == "experts" else {}
                )

    def needs_entries(self):
        yield self, self.D[:1]
        yield self.views["state_space"], self.heads[:2]
        yield self.views["attention"], (self.queries[0], self.key_head)
        yield self.views["experts"], (self.pick, self.E[1], self.N[0], *self.S[:-2])

    def state_masks(self, once):
        on, byte = self.has, self.menu.full(self.byte)
        once.holds(
            once.mask(self.byte.size, byte) - on("two_bytes") * self.F.public(byte, [1, 1, 0]) - on("three_bytes")
        )
        if "join" in self.menu.settings and self.views["state_space"]:  # Far requests have a group a card (scan_far.py).
            once.holds(on("state_space") * (self.menu.entries(self.group) - self.F.card.size))
        self.views["experts"] and once.room(
            on("experts") * (self.menu.entries(self.E) - self.menu.entries(self.pick)), self.menu.rooms["experts"]
        )

    def digits(self, key):
        return WEIGHTS[key].digits

    def word(self, name):
        """A count of entries, and so many times epsilon."""
        limits = (0, 14), (0, epsilon_bits(name))
        numbers = self.epsilons[name] if self.epsilons else (None, None)
        return [
            self.menu.word(f"model/super/{name}_{what}", x, limit)
            for what, x, limit in zip(("count", "epsilon"), numbers, limits)
        ]

    def forms(self, code):
        """The stream's x and features."""
        return code - STREAM.middle, self.coded(code, self.three, CODE)

    def coded(self, row, byte, code):
        bits = [row[b] for b in range(-code.bits, 0)]
        forms = (
            int(constant) + sum(int(c) * bit for c, bit in zip(coefs, bits) if c)
            for coefs, constant in zip(code.coefs, code.constant)
        )
        pick = (
            (lambda i: self.F.public(byte, 1 * (np.arange(byte.size) == i)))
            if byte in self.menu.roomy
            else (lambda i: self.F.map((), byte, i))
        )
        return sum(pick(i) * form for i, form in enumerate(forms))

    # Steps

    def start(self, given, into):
        self.into = into
        with self.calling("start", args={"shift": self.shift}, first=given):
            self.new_stream(AFTER_NARROW, 2**self.shift * given, self.word("start")[1])

    def block(self, stream, w, into):
        views, F = self.views, self.F
        if (m := views["state_space"]) or not self.is_open:
            middle = self.menu.middle(self, m, stream)
            if m:
                m.into, m.name = middle, self.name + "/mamba"
                with F.tag("mamba"):
                    m.mamba(m.entered(stream), w)
            if through := views["through"]:
                middle.step += through.local(stream.step)
                self.menu.same(
                    through,
                    "through",
                    x=(stream.x, middle.x),
                    features=(stream.features, middle.features),
                    note=(stream.note, middle.note),
                )
            into.caps, stream = into.caps + middle.caps, middle
        for kind in "attention", "experts":
            if m := views[kind]:
                m.into, m.name = into, f"{self.name}/{kind}"
                with F.tag(kind):
                    getattr(m, kind)(m.entered(stream), w | {key: w["up"] for key in UPS.values() if "up" in w})

    def entered(self, stream):
        self.stream = SimpleNamespace(
            **{key: self.local(getattr(stream, key)) for key in ("x", "features", "step")}, note=stream.note
        )
        return self.stream

    def new_stream(self, cut, sums, epsilon):
        """Blocks of several kinds write one stream, each with a cut of its own."""
        F, into, t = self.F, self.into, self.wide("rest", self.D, {"rest": cut.shift, "box": STREAM})
        sums, root = t.store("sums", sums, cut.size), self.words("root", (), Step(cut, self.word("start")[0]))
        F.known(sums, 2**cut.size)  # by the inputs' lengths and the one-time bounds on lines and scales
        sums.brief, root.rule = True, partial(F.rule, by=t.table)
        F.settle(sums)
        uncapped, step = root((sums * sums).sum(self.D) + epsilon)
        scaled = sums * self.words("factor", (), Divide(cut.top + 1, cut.top))(2**cut.top, uncapped) + 2**cut.shift // 2
        v = Part(F, into.table, {"code": STREAM.bits})
        t.lay(lambda a: {"rest": a % 2**cut.shift, "box": a >> cut.shift}, scaled)
        v.lay(lambda a: {"code": STREAM.code(a >> cut.shift)}, scaled)
        F.writes |= {"value": into.table, "out": into.x, "features": into.features, "step": into.note}
        for a, value in (into.x, into.x.definition), (into.features, into.features.definition), (into.note, step):
            F.steps.append((a.array, False, a.axes, [value], lambda x: x))
        t.rule(2**cut.shift * self.local(into.x) + (t.rest + 2**cut.shift * t.box(v.code)) - scaled)
        into.step += step
        into.caps += root.step[-1]
        into.tables.append(root.table)

    def kept(self, keep):
        """The first serves all entries."""
        return keep.at({keep.axes: 0})

    def calling(self, call, name=None, w=(), keys="", args=None, **reads):
        return super().calling(
            call,
            name,
            w,
            keys,
            args=(args or {}) | {"slots": self.slot.size, "room": self.menu.rooms["experts"]},
            **reads,
        )

    def group_epsilon(self):
        return self.word("group")[1]

    def most(self, on):
        return self.menu.rooms["experts"]

    def convolved(self, stream, w, sums):
        """x has a table for each of two curves. Their stores share buffers."""
        made = []
        for kind in MIXERS:
            if m := self.views[kind]:
                m.name, self.F.shared = f"{self.name}/{kind}", {"silu": self.T, "note": self.T}
                made.append(Super.convolved(m, SimpleNamespace(features=m.local(stream.features)), w, sums))
                m.x = made[-1].value
        self.F.shared, self.F.buffers = {}, {}
        if self.is_open:
            return made[0]
        axes = flat((self.T, self.heads, self.channels))
        value = Virtual(
            self.name + "/x",
            sum(x.value for x in made),
            axes,
            made[0].value.array.but(axes={a: a.size for a in axes[1:]}),
        )
        self.F.known(value, max(SILUS[x].largest for x, _ in CURVES_OF.values()))  # One of the two is 0.
        self.F.derived |= {x.value for x in made}
        return SimpleNamespace(value=value, note=made[0].note)

    def gated(self, stream, w, scanned, z):
        """Each kind has a scan of its own x, so that the prover folds nothing for the other."""
        for m in filter(None, map(self.views.get, MIXERS)):
            own = {
                "y": self.F.local(scanned.y, m.slot),
                "value": Scan(m, m.x, *map(m.local, scanned.others[:3]), *scanned.others[3:]).value,
            }
            m.into = self.into
            Super.gated(m, m.entered(stream), w, SimpleNamespace(**vars(scanned) | own), z)

    def latent_features(self, latent, up):
        codes = (
            (self.views[name], LATENT_CODES[key]) for name, key in (("two_bytes", "up"), ("three_bytes", "finer_up"))
        )
        return self.F.store(
            "features",
            sum(m.switch() * self.coded(latent.code, self.byte, code) for m, code in codes if m),
            (self.T, self.byte, self.L),
            7,
        )

    # Tables

    def table(self, name, fields, tokens, features, lanes, hashed, wide, rows=0):
        width, features = sum(planes_of(fields).values()), flat(features)
        i = self.first_slot(features, width + -width % 4)
        i = min(i, self.first_slot(features, width), key=lambda i: size(features[i:]) * width % 4 > 0)
        return self.F.part(
            name,
            fields,
            (tokens, features[:i]),
            features[i:],
            lanes,
            features[:i],
            hashed,
            -width % (4 // gcd(size(features[i:]), 4)),
        )

    def score_place(self):
        chunk = self.triangle.fold, self.key_head, self.queries[0]
        return (self.slot, self.triangle.row, self.pos, chunk), chunk

    def one_hots(self, name, numbers, features, digits):
        """A digit's table has slots for all its room, and its one lies among the live ones."""
        F, hots = self.F, []
        for k, digit in enumerate(digits):
            divisor, full = size(digits[k + 1 :]), self.menu.full(digit)
            with self.calling(
                "one_hot",
                f"{name}{k}",
                args={"divisor": divisor, "size": full.size, "entries": 1, "modulus": digit.size},
                numbers=numbers,
            ):
                t = F.part("table", {"on": 1}, (self.slot, self.span, features), full, self.pos, features, hashed=True)
                where = F.note("list", numbers.axes, numbers, fill=lambda n, d=divisor, m=digit.size: n // d % m)
                t.lay(lambda a, b: {"on": a == b}, where, F.public(full, range(full.size)))
            F.rule(t.on.sum(full) - 1)
            hots.append(self.menu.narrowed(t.on.hot(full, where.array), digit))
            if full is not digit:
                F.rule(self.menu.narrowed(t.on, digit).sum(digit) - 1)
        return hots, None
