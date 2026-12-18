# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up transformer with every kind of rule, each beside the numpy code that fills its tables.

    python3 tests/toy.py [--cards 2] [--layers 2] [--balance] [--check | --large] [--kernel] [--plans]

writes the programs, and proves and checks on the CPU. --check only tests the rules on the model's trace.
--large only plans, at a real model's sizes, and --kernel also writes the kernel's schedule, and --plans its plans.
The function means nothing, and a few of its row words are left free.
"""

import argparse
import functools
import json
import os
import subprocess
import sys
from math import isqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from plan.check import Trace, check
from plan.function import Function, axes
from plan.tensors import aligned, flat, size

SMALL = dict(slot=4, span=2, d1=3, d2=1, d3=2, qh=3, kh=2, c1=1, n1=3, n2=2, expert=3, va=4, vb=6)
RUNNING = dict(weight_shape=64, weight_running=5120, running_width=64)
KERNEL = RUNNING | dict(moves=True, across=True, few_roots=True, sides=2)
LARGE = dict(slot=112, span=32, d1=8, d2=4, d3=5, qh=5, kh=8, c1=2, n1=32, n2=8, expert=16, va=256, vb=256)


class Toy:
    def __init__(self, config, **options):
        self.F = F = Function("toy", config["cards"], toy=config["sizes"] != LARGE, config=config, **options)
        F.may_wrap = True  # plan.bounds knows only powers of two as divisors
        spans = config["sizes"]["span"]
        for axis in axes(
            **config["sizes"],
            pos=32,
            key=32,
            dl=32,
            cl=32,
            nl=32,
            pair=2,
            other=2,
            keyspan=spans,
            tile=spans * (spans + 1) // 2,
        ):
            setattr(self, axis, axis)
        self.token = self.slot, self.span, self.pos
        self.T, self.E = (F.card, *self.token), (F.another_card("owner"), self.expert)
        self.D, self.N = (self.d1, self.d2, self.d3, self.dl), (self.n1, self.n2, self.nl)
        self.K = self.kh, self.pair, self.c1, self.cl
        self.Q = self.qh, *self.K
        self.passes = {}

        x, fresh, lines = self.embedding()
        step, hashed, used = 1, [], []
        for i in range(config["layers"]):
            self.name = f"layer{i}"
            with F.tag(self.name):
                w = self.weights(routed=i % 2)
                (q, qt), (k, kt), (v, vt) = (
                    self.rotary("q", x, w, self.Q),
                    self.rotary("k", x, w, self.K),
                    self.values(x, w),
                )
                o, heads, scores, o_table, o_rest = self.attention(q, k, v)
                F.tick(o_rest, *([norm] if i else []))
                F.tick(scores, *hashed, open=used)
                y, words, norm, _ = self.cut("norm", step * x + (o * w["o"]).sum(self.Q), hashed=False)
                hashed, used = [*fresh, heads, o_table, words], [w] if i else [w, lines]
                halves = [self.neurons("shared", y, w)]
                if i % 2:
                    hot, route = self.router(y, w)
                    halves.append(self.neurons("routed", y, w, hot))
                    hashed.append(route)
                x, words, x_rest, x_table = self.cut("x", words.step * y + sum(a for a, _ in halves), hashed=True)
                step, fresh = words.step, [words, x_table]
                F.tick(x_rest, qt, kt, vt)
                F.tick(*(t for _, t in halves))
        F.tick(norm)
        self.answer(x, step)

    def run(self, name, reads, writes):
        """Makes the decorated function a call. Its arguments are the roles' buffers."""

        def add(code):
            self.F.call(key := f"{name}/{len(self.passes)}", {}, reads, writes)
            self.passes[key] = code

        return add

    def table(self, name, place, slots, lanes, hashed=False, **fields):
        return self.F.table(f"{self.name}/{name}", (self.token, place), slots, lanes, fields, place, hashed)

    def row_words(self, name, place, slots, **fields):
        return self.F.table(f"{self.name}/{name}", (self.slot, self.span, place), slots, self.pos, fields, place, True)

    def store(self, name, a, on, digits):
        """Stores a tensor, by a call that just works out its definition."""
        stored = self.F.stored(f"{self.name}/{name}", a, on, digits)
        reads, value = self.worked(a, on)

        @self.run(f"store/{name}", reads, {"out": stored})
        def _(out, **bufs):
            out[:] = value(bufs).reshape(out.shape)

        return stored

    def worked(self, a, on):
        """The roles that a call must read to know the tensor a, and the function that gets it from them."""
        arrays = list({x.buffer: x for x in Trace.inputs(a)}.values())

        def value(bufs):
            trace = Trace(self.F, {x.buffer: bufs[f"in{i}"] for i, x in enumerate(arrays)})
            return trace.evaluate(a, flat(on)).astype(np.int64)

        return {f"in{i}": x for i, x in enumerate(arrays)}, value

    def lay(self, t, a, fields, on=None):
        """Fills a table with the fields that a function makes from the values of a."""
        reads, value = self.worked(a, on or t.axes)

        @self.run(f"lay/{t.name}", reads, {"out": t})
        def _(out, **bufs):
            out[:] = t.pack(
                {name: np.broadcast_to(x, [axis.size for axis in t.axes]) for name, x in fields(value(bufs)).items()}
            )

    def one_hot(self, t):
        """The table's field hot, with its list."""
        places = self.F.buffer(f"{t.name}/list", "list", self.T)
        self.F.rule(t.hot.sum(t.slots) - 1)

        @self.run(f"list/{t.name}", {"table": t}, {"out": places})
        def _(table, out):
            out[:] = aligned(t.unpack(table)["hot"], t.axes, self.T + t.slots).reshape(*out.shape, -1).argmax(-1)

        return t.hot.hot(t.slots, places)

    def weights(self, routed):
        D, N, E = self.D, self.N, self.E
        shapes = {
            "q": (self.Q, D),
            "k": (self.K, D),
            "v": (self.K, D),
            "o": (self.Q, D),
            "shared.gate": (N, D),
            "shared.up": (N, D),
            "shared.down": (D, N),
        }
        if routed:
            shapes |= {
                "router": (E[::-1], D),
                "routed.gate": ((E, N[0]), (N[1:], D)),
                "routed.up": ((E, N[0]), (N[1:], D)),
                "routed.down": ((E, D[:2]), (D[2:], N)),
            }
        w = self.F.weights(self.name, {key: (*shape, 1) for key, shape in shapes.items()})
        self.F.fetch(w)
        self.F.wait(w)
        return w

    def embedding(self):
        F, self.name = self.F, "embedding"
        w = F.weights(self.name, {"lines": ((self.va, self.vb), self.D, 2)})
        F.fetch(w)
        F.wait(w)
        tables, x = [], 8 * w["lines"]
        for digit in self.va, self.vb:
            tables.append(t := self.row_words(digit, (), digit, hot=1))
            self.lay(
                t,
                F.public(digit, range(digit.size)),
                lambda i, n=digit.size: dict(hot=i == np.random.default_rng(n).integers(n, size=(*i.shape[:3], 1, 32))),
            )
            x = x * self.one_hot(t)
        F.hash(*tables)
        return self.store("x", x.sum(self.va, self.vb), (self.T, self.D), 2), tables, w

    def rotary(self, name, x, w, H):
        """Divides by a public table. The remainder has two forms, and only the copies prove which one was laid."""
        F, pair, other = self.F, self.pair, self.other
        on = self.span, self.pos, self.c1, self.cl
        angle = np.outer(np.arange(size(on[:2])), 0.8 ** np.arange(size(on[2:])))
        cos, sin, d = (
            F.public(on, x.astype(int))
            for x in (32 * np.cos(angle), 32 * np.sin(angle), 3072 + 1000 * np.cos(3 * angle))
        )
        y = (x * w[name]).sum(self.D)
        if name == "q":  # k goes without, to try both ways.
            y = self.store("q/sum", y, (self.T, H), 3)
        a = cos * y + sin * (F.public((pair, other), [[0, -1], [1, 0]]) * y.at({pair: other})).sum(other)
        t = self.table(name, [h for h in H[:-1] if h != self.kh], self.kh, self.cl, rest=11, high=1)
        divisor = aligned(d.data.astype(int), on, t.axes)
        self.lay(t, a, lambda a: dict(high=(high := a % divisor >= 2048), rest=a % divisor - high * (divisor - 2048)))
        quotient = self.store(name, (a - t.rest - (d - 2048) * t.high) / d, (self.T, H), 2)
        t.whole(quotient, 15)
        return quotient, t

    def values(self, x, w):
        y = (x * w["v"]).sum(self.D)
        t = self.table("v", (), self.K[:-1], self.cl, rest=6)
        self.lay(t, y, lambda y: dict(rest=y % 64))
        v = self.store("v", (y - t.rest) / 64, (self.T, self.K), 2)
        t.whole(v, 15)
        return v, t

    def attention(self, q, k, v):
        F, T, Q, span, pos, key, tile, qh, kh = (
            self.F,
            self.T,
            self.Q,
            self.span,
            self.pos,
            self.key,
            self.tile,
            self.qh,
            self.kh,
        )
        rows, columns = np.tril_indices(span.size)
        triangle = F.map(tile, (span, self.keyspan), rows * span.size + columns)
        queries = F.map(tile, span, rows)
        k, v = (a.at({span: self.keyspan, pos: key}) for a in (k, v))
        dead = F.public(tile, 1 * (rows == columns)) * F.public((pos, key), np.triu(np.ones((32, 32), int), 1))

        heads = self.row_words("heads", qh, kh, top=18, total=18)
        t = F.table(
            f"{self.name}/scores", (self.slot, tile, pos, qh), kh, key, dict(gap=19, dead=1, near=3), chunk=self.slot
        )
        self.lay(heads, q.sum(self.K[1:]), lambda x: dict(top=x + 2**17))
        gap = (queries * heads.top).sum(span) + 2**17 - (triangle * q * k).sum(span, self.keyspan, self.K[1:])
        self.lay(t, 2 * gap + dead, lambda x: dict(gap=x >> 1, dead=x & 1, near=(~x >> 13 & 7) * (~x & 1)))
        t.rule(t.gap - gap)
        t.rule(t.dead - dead)
        for i in range(3):
            t.bit((1 - t.gap[12 + i]) + (1 - t.dead) - 2 * t.near[i])
        coarse, fine = self.store("coarse", t.near + 1 - t.dead, t.axes, 1), self.store(
            "fine", 16 - t.gap[8:12], t.axes, 1
        )
        P = self.store("P", coarse * fine, t.axes, 2)
        total = (queries * P).sum(tile, key)
        self.lay(heads, 2**18 * total + heads.top, lambda x: dict(top=x % 2**18, total=x >> 18))
        F.rule(heads.total - total)

        a = (triangle * P * v).sum(tile, self.keyspan, key)
        value = self.table("o", qh, self.K[:-1], self.cl, hashed=True, value=10)
        rest = self.table("o/rest", (qh, kh), self.K[1:-1], self.cl, rest=18, slack=18)
        self.lay(value, 2**18 * a + heads.total, lambda x: dict(value=(x >> 18) // (x % 2**18) + 512))
        F.hash(heads, value)
        o = self.store("o", value.value - 512, (T, Q), 2)
        self.lay(
            rest,
            2**18 * (a - heads.total * o) + heads.total,
            lambda x: dict(rest=x >> 18, slack=x % 2**18 - 1 - (x >> 18)),
        )
        rest.rule(heads.total * o + rest.rest - a)
        rest.rule(rest.rest + rest.slack + 1 - heads.total)
        return o, heads, t, value, rest

    def cut(self, name, V, hashed):
        """Divides each row by the least step that brings its rms under 32."""
        F, T, D, (d1, d2, d3, dl) = self.F, self.T, self.D, self.D
        V = self.store(f"{name}/sum", V, (T, D), 3)
        squares, unit = self.store(f"{name}/squares", (V * V).sum(D), T, 6), 1024 * size(D)
        words = self.row_words(f"{name}/words", (), (), step=12, under=36, over=36)

        def least(x):
            d = np.vectorize(isqrt)(x // unit) + 1
            return dict(step=d, under=unit * d * d - 1 - x, over=x - unit * (d - 1) ** 2)

        self.lay(words, squares, least)
        d = words.step
        F.rule(unit * (d * d) - 1 - words.under - squares)
        F.rule(unit * ((d - 1) * (d - 1)) + words.over - squares)

        def fields(x):
            value, rest = np.divmod(x >> 12, x % 4096)
            return dict(value=value + 512, rest=rest, slack=x % 4096 - 1 - rest)

        rest = self.table(f"{name}/rest", (d1, d2), d3, dl, rest=12, slack=12, **({} if hashed else dict(value=10)))
        value = self.table(name, d1, (d2, d3), dl, hashed=True, value=10) if hashed else rest
        for t in dict.fromkeys((rest, value)):
            self.lay(t, 4096 * V + d, lambda x, t=t: {key: a for key, a in fields(x).items() if key in t.fields})
        F.hash(words, *[value] * hashed)
        x = self.store(name, value.value - 512, (T, D), 2)
        rest.rule(d * x + rest.rest - V)
        rest.rule(rest.rest + rest.slack + 1 - d)
        return x, words, rest, value

    def router(self, y, w):
        t = self.row_words("route", (), self.E, hot=1, **({"gap": 15} if self.F.program.toy else {}))
        logits = (y * w["router"]).sum(self.D)

        def fields(x):
            flat = x.reshape(*x.shape[:3], -1, 32)
            hot = flat.argmax(3, keepdims=True) == np.arange(flat.shape[3])[:, None]
            return dict(hot=hot.reshape(x.shape), gap=x.max((3, 4), keepdims=True) - x)

        self.lay(t, logits, fields)
        hot = self.one_hot(t)
        self.F.rule((hot * logits).sum(self.E) - logits - getattr(t, "gap", 0))
        self.F.hash(t)
        return hot, t

    def neurons(self, name, y, w, hot=None):
        T, N = self.T, self.N

        def times(a, key, inputs):
            return (hot * a * w[f"{name}.{key}"]).sum(self.E, inputs) if hot else (a * w[f"{name}.{key}"]).sum(inputs)

        gate = times(y, "gate", self.D) + 2**20
        t = self.table(name, self.n1, self.n2, self.nl, gate=21, rest=10)
        self.lay(t, gate, lambda x: dict(gate=x))
        t.rule(t.gate - gate)
        s = self.store(f"{name}/s", t.gate[6:] - 2**14, (T, N), 2)
        u = self.store(f"{name}/u", times(y, "up", self.D), (T, N), 3)
        self.lay(t, 2**21 * (s * u) + t.gate, lambda x: dict(gate=x % 2**21, rest=(x >> 21) % 1024))
        h = self.store(f"{name}/h", (s * u - t.rest) / 1024, (T, N), 3)
        h.reach = int(os.environ.get("REACH", 0)) or None
        t.whole(h, 23)
        return times(h, "down", N), t

    def answer(self, x, step):
        """Tells each slot a random sum of its last stream, and of the steps of the tokens after."""
        F, position, after = self.F, (self.span, self.pos), (self.keyspan, self.key)
        if not F.plan:
            return
        masks = F.masks((F.card, self.slot))
        shift = F.map(position, after, (np.arange(size(position)) + 1) % size(position))
        a = (F.coins(self.D[:-1]) * F.coins(self.dl) * x).sum(self.D) + (shift * step.at({position: after})).sum(after)
        F.tell((F.coins(position) * a).sum(position) + F.coins(()) * step.at({position: 5}), masks)


@functools.cache
def model(config):
    return Toy(json.loads(config), plan=False)


def call(name, args, bufs, config):
    model(json.dumps(config)).passes[name](**bufs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cards", type=int, default=2)
    parser.add_argument("--layers", type=int, default=2)
    parser.add_argument("--sides", type=int, default=1)
    for flag in "balance", "check", "large", "kernel", "plans":
        parser.add_argument(f"--{flag}", action="store_true")
    options = parser.parse_args()
    config = dict(
        cards=8 if options.large else options.cards,
        layers=options.layers,
        kernel=options.kernel,
        sizes=LARGE if options.large else SMALL,
    )
    out = ROOT / "out" / ("toy-large" if options.large else f"toy{options.cards}")
    out.mkdir(parents=True, exist_ok=True)

    if not options.large:
        F, random = model(json.dumps(config)).F, np.random.default_rng(0)
        for w in (w for commitment in F.commitments for w in commitment.values()):
            digits = np.zeros((w.array.buffer.digits, size(w.axes)), np.int8)
            digits[0] = random.integers(-7, 8, size(w.axes))
            (out / w.name).parent.mkdir(parents=True, exist_ok=True)
            digits.tofile(out / w.name)
        if options.check:
            sys.exit(not check(F, call, out))

    settings = KERNEL if options.kernel else RUNNING | dict(sides=options.sides)
    F = Toy(config, balance=options.balance, **settings | (dict(moves="plans") if options.plans else {})).F
    F.finish(out / "program", setup=out / "setup")
    print(F.report(), flush=True)
    if not options.large:
        subprocess.run(
            [sys.executable, ROOT / "tests/prove.py", out, out / "out", ROOT / "cpu/prove", "--model", __file__],
            check=True,
        )


if __name__ == "__main__":
    main()
