# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The stream, the schedule, and what all blocks use (FUNCTION.md).

    python3 -m functions.super.rules PROGRAM SETUP [setting=value ...]

With packed=true requests share slots (spec/ENDS.md section 5). A slot of more rows than a request has the tables of a text that long.
"""

import json
import re
import sys
from functools import partial
from hashlib import blake2b
from math import gcd
from types import SimpleNamespace

import numpy as np

from functions.ends.layout import Layout, with_rows
from functions.ends.rules import Ends
from functions.ints.small import ENGINE
from functions.super.attention import Attention
from functions.super.experts import Experts
from functions.super.format import *
from functions.super.gadgets import Divide, Step
from functions.super.mamba import Mamba
from functions.super.recipes import Recorded, planes_of, split
from functions.versions import rules
from plan.function import axes
from plan.tensors import flat, size

# Stores are dropped and made again until plan.memory counts at most "room" GB, which the prover fits in 82.
# Without ends, the first stream is read from the file "input", and the last is only hashed.
SUPER = {
    "cards": 8,
    "slots": 40,
    "room": 79.3,
    "positions": 1024,
    "width": 4096,
    "heads": 128,
    "groups": 8,
    "queries": 32,
    "key_heads": 2,
    "latent": 1024,
    "experts": 512,
    "chosen": 22,
    "neurons": 2688,
    "shared": 5376,
    "downs": downs_of("E" * 40),
    "ends": {"vocabulary": 131072, "lines": 131072, "stops": [2, 11]},
    "safeguard": {},
    "pattern": "MEMEMEM*E" * 3 + "MEMEMEMEM*E" * 4 + "MEMEMEM*E" + "MEMEMEME",
}
ROWS, COLUMNS = 256, 2**14  # The most in a table's place, and in a row of weights that lie on every card.
PLACE = 512  # of the running fold. Weights with shorter rows share one small commitment.


class Super(Mamba, Attention, Experts):
    def __init__(self, config, trial=False, **options):
        self.config = c = with_rows(config) if config.get("rows") else config
        self.longest = c.get("longest", c["positions"])
        short = {"ends": None, "positions": min(self.longest, LONGEST), "rows": 0, "long": False}  # for all lengths
        self.closes = None if trial else Super(config | short, trial=True, plan=False).closing_ticks()
        assert (
            self.longest in (*range(LONGEST), *range(LONGEST, VERY_LONGEST + 1, LONGEST))
            and c["heads"] <= 16 * c["groups"]
        )
        assert (
            all(c[key] <= SUPER[key] for key in ("width", "groups", "latent", "experts", "chosen", "neurons", "shared"))
            and c["queries"] <= 96
        )
        self.F = Recorded("super", c["cards"], config=c | {"curves": CURVES, "codes": CODES}, **options)
        shape = {key: c[key] for key in SUPER if key not in ("cards", "slots", "room", "positions", "safeguard")} | {
            "input_point": c.get("input_point", EMBEDDING)
        }
        if self.F.plan:  # The head's turns belong to the plan.
            shape["ends"] = {key: x for key, x in (c["ends"] or {}).items() if key != "at_once"}
        self.F.program.header["model"] = (
            "super, settings "
            + blake2b(repr((shape, CODES, NUMBERS, CURVES)).encode(), digest_size=32).hexdigest()
            + rules(self.F, "super")
        )
        self.F.whole_bits = 88  # Divisors over 2^37 have a shorter reach.
        self.layers = layers_of(kinds_of(c["pattern"], c["downs"]))
        self.make_axes()
        self.schedule()
        if self.F.plan and c.get("room") and not options.get("once"):
            for value, features in self.streams:
                with self.F.program.recipe(1.1):
                    self.F.program.call("super_features", {}, {"value": value.planes}, {"features": features.array})
            self.F.save_memory(1e9 * c["room"])

    def make_axes(self):
        F, c, spans = self.F, self.config, self.config["positions"] // 32
        self.slot, self.span, self.pos, self.keyspan, self.key, self.two = axes(
            slot=c["slots"], span=spans, pos=32, keyspan=spans, key=32, two=2
        )
        self.position, self.keys = (self.span, self.pos), (self.keyspan, self.key)
        self.T, self.D = (F.card, self.slot, *self.position), (axes(d=8), *split("d", c["width"] // 8, 4, 4, 32))
        self.W = axes(byte=CODE_BYTES), *self.D  # of the stream's features
        self.layout = c.get("packed") and Layout(F, self.T, self.longest // 32)
        self.listed = {"layout": self.layout.first} if self.layout else {}
        self.shapes = {**self.mamba_axes(), "*": self.attention_axes(), **self.experts_axes()}
        for kind, shape in self.shapes.items():
            shape |= {LAST[kind] + word: self.D[:1] for word in WORDS}

    # The schedule

    def ends(self):
        more, digits = self.config["ends"], (WEIGHTS[key].digits for key in ("embedding", "head"))
        if self.F.plan and more is not None and self.config.get("safeguard") is not None:
            more = more | {"safeguard": self.config["safeguard"] | {"layers": len(self.layers)}}
        return more is not None and Ends(
            self.F,
            self.T,
            self.D,
            LOGIT,
            25,
            *digits,
            inputs=self.W,
            layout=self.layout,
            **{"at_once": self.slot.size} | more,
        )

    def schedule(self):
        """One tick follows each layer. A table waits until all that read it have ticked."""
        F, ends, self.ticks, self.unused, self.streams = self.F, self.ends(), [], set(), []
        if ends:
            first = ends.embed()
            self.unused |= {*ends.tables, ends.head}
        else:
            given = F.weights("input", {"lines": (self.T[:2], (self.position, self.D), WEIGHTS["embedding"].digits)})
            F.fetch(given)
            F.wait(given)
            first = given["lines"]
        self.coming = self.weights()
        joined = [bool(self.config.get("join")) and kinds[-1] == "*" for kinds in self.layers[:-1]] + [
            False,
            False,
        ]  # with the next layer
        F.fetch(*self.coming[: 1 + joined[0]])
        shift = START - self.config.get("input_point", EMBEDDING)
        with F.calling("start", "start", {"shift": shift}, first=first):
            self.stream = self.new_stream(AFTER_NARROW, 2**shift * first, (size(self.D) << 2 * START) // self.config.get("epsilon", EPSILON))
        if guard := ends and ends.safeguard:
            self.unused |= {*guard.tables, guard.weights}
        self.probe(guard, [self.stream])
        for i, kinds in enumerate(self.layers):
            w, *self.coming = self.coming
            with F.tag(f"layer{i}"):
                pulls = kinds[-1] in "EF"  # Uploads would hold up the copies of experts between cards.
                ahead = self.coming[: 0 if joined[i] else 1 + joined[i + 1]]
                F.fetch(*ahead * (not pulls))
                F.wait(w)
                streams = []
                for self.kind in kinds:
                    block = {"*": self.attention, "E": self.experts, "F": self.experts}.get(self.kind, self.mamba)
                    self.name = f"layer{i}/{block.__name__}"
                    with F.tag(block.__name__):
                        self.stream = block(self.stream, w)
                    streams.append(self.stream)
                F.fetch(*ahead * pulls)
                self.probe(guard, streams)
                if not joined[i]:
                    self.tick()
        with F.tag("end"):
            F.fetch(ends.head if ends else {})
            self.tick()  # The last neurons make room for the head.
            if ends:
                ends.judge(
                    self.stream.features, lambda *tables: self.tick(*ends.tables, *guard.tables if guard else ())
                )
            self.stream.tables, self.unused = [], set()
            while not all(t.hashed or t in F.closed for t in F.tables) or any(copy.varying for copy in F.copies):
                self.tick()

    def probe(self, guard, streams):
        """The safeguard reads the last of these streams, and whether any was capped."""
        if guard:
            sums, old = guard.probe(streams[-1].x, sum(stream.tables[0].step[-1] for stream in streams))
            self.unused = self.unused.difference(old) | {sums}

    def tick(self, *kept):
        F = self.F
        tables, weights = ([x for x in xs if x not in F.closed] for xs in (F.tables, F.commitments))
        needed = self.unused.union(kept, self.stream.tables, *(t.sources() for t in tables if not t.hashed))
        later = {t for t in tables if t in needed and not t.hashed}
        needed.update(
            *(rule.reads for rule, _ in F.waiting if rule.reads & later),
            (x.commitment for w in self.coming for x in w.values()),
        )
        self.ticks.append([w for w in weights if w not in needed])
        with F.tag("tick"):
            F.tick(
                *(t for t in tables if t not in needed or not (t.hashed or t in later)),
                open=self.ticks[-1],
                hash=[t for t in tables if t.hashed and not t.fixed],
            )

    def closing_ticks(self):
        """By tensor, after a trial with a commitment for each. Those that read one stream wait for the last, so as to leave it like claims."""
        left = [w for w in self.F.commitments if w not in self.F.closed]
        ticks = {path: tick for tick, closing in enumerate([*self.ticks, left]) for w in closing for path in w}
        last = {"z": "x", "z_scale": "x", "step": "x", "latent": "shared_up"}
        return {
            path: max(tick, ticks[re.sub(r"(?<=\d/).*", lambda key: last.get(key[0], key[0]), path)])
            for path, tick in ticks.items()
        }

    def tree_of(self, tick):
        """A commitment takes all that close together, until it has a layer's experts."""
        return f"rows{len({t for path, t in self.closes.items() if t < tick and path.endswith('/down')}):02}"

    def weights(self):
        """For each layer, its tensors by key."""

        def rows_and_columns(on):
            """The experts stay in their buffers, so their rows are whole places."""
            cuts = [i for i in range(1, len(on) + 1) if size(on[:i]) % self.F.card.size == 0]
            cuts = [i for i in cuts if on[0].is_card and size(on[i:]) % PLACE == 0] or cuts
            i = next((i for i in cuts if size(on[i:]) <= COLUMNS), cuts[-1])
            return on[:i], on[i:]

        layers, trees = [
            {key: on for kind in kinds for key, on in self.shapes[kind].items()} for kinds in self.layers
        ], {}
        for i, layer in enumerate(layers):
            for key, on in layer.items():
                path, (rows, columns) = f"layer{i}/{key}", rows_and_columns(flat(on))
                tree = (
                    path if not self.closes else "scales" if size(columns) <= PLACE else self.tree_of(self.closes[path])
                )
                trees.setdefault(tree, {})[path] = rows, columns, WEIGHTS[key].digits
        made = {
            path: w
            for name in sorted(trees, key=lambda name: (name[0], len(name), name))
            for path, w in self.F.weights(name, trees[name]).items()
        }
        return [{key: made[f"layer{i}/{key}"] for key in layer} for i, layer in enumerate(layers)]

    # Tables

    def table(self, name, fields, tokens, features, lanes, hashed, wide):
        """The last features are slots. An entry's planes are filled up until a place has a multiple of four."""
        width, features = sum(planes_of(fields).values()), flat(features)
        for i in range(len(features) + 1):
            slots = size(features[i:])
            if slots * (width + (spare := -width % (4 // gcd(slots, 4)))) <= ROWS:
                break
        return self.F.part(
            name, fields, (tokens, features[:i]), features[i:], lanes, features[: i * wide], hashed, spare
        )

    def wide(self, name, features, fields, hashed=False):
        return self.table(name, fields, self.T[1:], flat(features)[:-1], flat(features)[-1], hashed, True)

    def words(self, name, features, fields, hashed=True):
        """A table whose lanes are tokens. Where many claims end, its features are chunks, so that their weights are short."""
        return self.table(
            name, fields, (self.slot, self.span), features, self.pos, hashed, not hashed or name in ("state", "words")
        )

    def word_axes(self, features):
        return flat((self.T[:3], features, self.pos))

    def one_hots(self, name, numbers, features, digits):
        """A hashed one-hot for each digit of the noted numbers. Returns these, and the number that they spell."""
        F, features, hots, number = self.F, flat(features), [], 0
        for k, digit in enumerate(digits):
            i = next(i for i in range(len(features) + 1) if size(features[i:]) * digit.size <= ROWS)
            divisor, count = size(digits[k + 1 :]), self.count(digit)
            args = {"divisor": divisor, "size": digit.size, "entries": size(features[i:])}
            with F.calling("one_hot", f"{self.name}/{name}{k}", args, numbers=numbers):
                t = F.part(
                    "table",
                    {"on": 1},
                    (self.slot, self.span, features[:i]),
                    (features[i:], digit),
                    self.pos,
                    hashed=True,
                )
                where = F.note("list", numbers.axes, numbers, fill=lambda n, d=divisor, m=digit.size: n // d % m)
                t.lay(lambda a, b: {"on": a == b}, where, count)
            F.rule(t.on.sum(digit) - 1)
            hots.append(t.on.hot(digit, where.array))
            number += divisor * (count * t.on).sum(digit)
        return hots, number

    # What all blocks use

    def calling(self, call, name=None, w=(), keys="", **reads):
        """The call reads the weights with these keys, and their scales, taps and biases."""
        own = {key: w[key] for key in w if re.sub("_(scale|taps|bias|keep|least)", "", key) in keys.split()}
        return self.F.calling(call, f"{self.name}/{name or call}", **{"w_" + key: x for key, x in own.items()}, **reads)

    def count(self, on):
        return self.F.public(on, range(size(flat(on))))

    def most(self, on):
        """A number over all of count's."""
        return size(flat(on))

    def earlier(self, a):
        return a.at({self.position: self.keys})

    def before_start(self, back, *more):
        """1 where a position so far back, by less than a span, lies before the request's start."""
        F, layout, on = self.F, self.layout, (more, self.position)
        if not layout:
            return F.public(on, 1 * (np.arange(size(self.position)) < back))
        return layout.once(layout.starts() * F.public((more, self.pos), 1 * (np.arange(32) < back)), (self.T[:2], on))

    def looking_back(self, back, *more):
        """Picks the key so far back, unless it is before the request's start."""
        F, layout, on, keys = self.F, self.layout, (more, self.position), np.arange(size(self.position)) - back
        inside = (
            layout.once(1 - self.before_start(back, *more), (self.T[:2], on))
            if layout
            else F.public(on, 1 * (keys >= 0))
        )
        return F.map(on, self.keys, keys.clip(0)) * inside

    def previous(self, a):
        return (self.last * self.earlier(a)).sum(self.keys)

    def times(self, x, w, key):
        a = (x * w[key]).sum([axis for axis in w[key].axes if axis in x.axes])
        return w[key + "_scale"] * a if key + "_scale" in w else a

    def counted(self, features):
        """The number of a row's entries."""
        return size(flat(features))

    def new_row(self, cut, box, sums, features, epsilon=0):
        """A cut of rows on these features, whose result is boxed and hashed."""
        t, n = self.wide("rest", features, {"rest": cut.shift, "box": box}), self.counted(features)
        sums, root = t.store("sums", sums, cut.size), self.words("root", (), Step(cut, n))
        self.F.known(sums, 2**cut.size)  # by the inputs' lengths and the one-time bounds on lines and scales
        sums.brief, root.rule = True, partial(self.F.rule, by=t.table)
        self.F.settle(sums)
        uncapped, step = root((sums * sums).sum(features) + epsilon)
        scaled = sums * self.words("factor", (), Divide(cut.top + 1, cut.top))(2**cut.top, uncapped) + 2**cut.shift // 2
        v = self.wide("value", features, {"code": box.bits}, hashed=True)
        t.lay(lambda a: {"rest": a % 2**cut.shift, "box": a >> cut.shift}, scaled)
        v.lay(lambda a: {"code": box.code(a >> cut.shift)}, scaled)
        x = v.store("out", v.code - box.middle, box.bits - 1)
        t.rule(2**cut.shift * x + (t.rest + 2**cut.shift * t.box(v.code)) - scaled)
        return SimpleNamespace(
            x=x,
            code=v.code,
            step=step,
            rest=t,
            tables=[root.table, v.table],
            note=self.F.note("step", self.T, step, bits=39),
        )

    def ended(self, w, update):
        old, cut, (keep, least) = self.stream, AFTER[self.kind], (w[LAST[self.kind] + word] for word in WORDS)
        return self.new_stream(cut, self.kept(keep) * (old.step * old.x) + update, 2**cut.point * least.sum(least.axes))

    def kept(self, keep):
        """Each eighth of the stream's entries has its own."""
        return keep

    def new_stream(self, cut, sums, epsilon):
        stream = self.new_row(cut, STREAM, sums, self.D, epsilon)
        stream.features = self.features(stream, self.W)
        self.streams.append((stream.tables[1], stream.features))
        return stream

    def features(self, row, on, code=CODE):
        bits = [row.code[b] for b in range(-code.bits, 0)]
        forms = (
            int(constant) + sum(int(c) * bit for c, bit in zip(coefs, bits) if c)
            for coefs, constant in zip(code.coefs, code.constant)
        )
        return self.F.store(
            "features", sum(self.F.map((), on[0], i) * form for i, form in enumerate(forms)), (self.T, on), 7
        )

    def add(self, w, notes=None, **inputs):
        """The next stream. Each input meets the weights of its name. The call reads the notes in their place."""
        old, reads = self.stream, {"in_" + key: x for key, x in (notes or inputs).items()}
        with self.calling(
            "add",
            None,
            w,
            " ".join(inputs),
            args={"block": self.name.split("/")[1]},
            x=old.x,
            old_step=old.note,
            **reads,
        ):
            return self.ended(w, sum(self.times(x, w, key) for key, x in inputs.items()))


def own(folder):
    """The sizes that a converted folder tells. Older folders are Super's."""
    return SUPER | (json.loads(path.read_text()) if (path := Path(folder, "sizes.json")).exists() else {})


def settings(words):
    return {
        key: value if key in ("pattern", "downs", "size", "frame") else json.loads(value)
        for key, value in (word.split("=", 1) for word in words if "=" in word)
    }


def engine(config):
    own = {
        "widest_rider": ROWS,
        "running_width": PLACE,
        "byte_price": 41_000,
        "together": False,
        "thrifty": True,
        "slopes": 2**26,
    }
    return ENGINE | own | config.get("engine", {})


if __name__ == "__main__":
    config = SUPER | settings(sys.argv[3:])
    F = Super(config, toy=False, **engine(config)).F
    F.finish(sys.argv[1], setup=sys.argv[2])
    print(F.report())
