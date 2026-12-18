# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""F in numpy, as the calls of a program (cpu/TRACE.md). The CUDA pass must give the same buffers.

args["tables"] gives each table's fields and its slots and skip. Its entries come in runs of 32, in the order of the
tensor that they belong to: run (a x slots + b) x skip + c lies in slot b of place a x skip + c. Row words have the
32 positions of a span as their lanes.
"""

from math import isqrt, prod

import numpy as np

from functions.ends import layout, model as ends
from functions.ints.settings import (
    CARRY_BITS,
    CARRY_SHIFT,
    CODES,
    GROUP,
    HEAD,
    NEAR,
    SHARE_SHIFT,
    SHELF,
    SPLIT,
    Steps,
    curve_planes,
    curve_value,
    finer_v,
    holds,
    narrow_cut,
)
from plan.extra import extra
from plan.program import PRIME


def times(x, w):
    """Rows times lines. Doubles are exact at these sizes."""
    return (x.astype(float) @ w.astype(float).swapaxes(-1, -2)).astype(np.int64)


def rounded(x, shift):
    return np.divmod(x + (1 << shift - 1), 1 << shift)


def clamp(y, bits, top):
    cell = y >> bits - top
    excess = cell - cell.clip(0, (1 << top) - 1)
    return y - (excess << bits - top), excess


def floor_words(numerator, divisor):
    return {"m": numerator // divisor, "rest": numerator % divisor, "room": divisor - 1 - numerator % divisor}


class Call:
    def __init__(self, args, bufs, config):
        self.args, self.bufs, self.config = args, bufs, config
        self.tokens = prod(config.get(key, 0) for key in ("cards", "slots", "positions"))
        self.code = next((code for code in (*CODES.values(), SPLIT) if code.args == args.get("code")), None)
        self.routed_code, self.routed_cut = (
            (SPLIT, narrow_cut(self.code)) if args.get("narrow") else (self.code, args.get("extra", 3) + 1)
        )

    def rows(self, role):
        return self.bufs[role].reshape(self.tokens, -1)

    def starts(self):
        """For each slot and row, the first row of its request."""
        first = self.bufs.get("layout", np.zeros(self.tokens // 32, int))
        return 32 * np.repeat(first.astype(int), 32).reshape(-1, self.config["positions"])

    def sums(self, x, role):
        return times(x, self.bufs[role].reshape(-1, x.shape[-1]))

    def put(self, **values):
        for role, x in values.items():
            if role in self.bufs:
                self.bufs[role][:] = x.reshape(self.bufs[role].shape)

    def lay(self, role, curve=(), **values):
        """Fills a table with a curve's planes, then those of the other fields."""
        if role not in self.bufs:
            return
        table, planes = self.args["tables"][role], list(curve)
        for name, n in table["fields"].items():
            if name in values:
                x = values[name] + (1 << n - 1 if name == "excess" or role == "code" and self.args.get("signed") else 0)
                if name == "excess" and self.args.get("unsigned"):
                    x = values[name] ^ values[name] >> 63
                assert not (x >> n).any(), f"{role}.{name} doesn't fit"
                planes += [values[name] >> i & 1 for i in range(n)]
        assert len(planes) == sum(table["fields"].values())
        planes = [p.reshape(-1, table["slots"], table["skip"], 32).swapaxes(1, 2) for p in planes]
        ends.lay(self.bufs[role], planes, table["slots"])

    def lay_words(self, role, curve=(), **values):
        def turn(x):
            return x.reshape(self.tokens // 32, 32, -1).swapaxes(1, 2)

        self.lay(role, map(turn, curve), **{name: turn(x) for name, x in values.items()})

    def scaled(self, m):
        """The remainder, code and excess of m V, and x."""
        a, bits = self.args, self.args["bits"]
        y, low = np.divmod(m * self.rows("sum"), 1 << a["shift"])
        extra = a.get("extra", 3)
        code, excess = clamp(y + (1 << bits - 1) + (1 << extra - 1), bits, a["top"])
        return (
            low,
            code,
            excess - a.get("unsigned", 0) * (1 - (code >> bits - 1)),
            2 * code - (1 << bits) - ((1 << extra) - 1),
        )

    def routed(self, share, x):
        return share * x + (2 * self.routed_code.half + 1 << self.args["share_bits"] + self.routed_cut - 1)

    def norm(self):
        a, V, bits = self.args, self.rows("sum"), self.args["bits"]
        squares = (V.astype(object) ** 2).sum(1) + int(a["eps"])
        root = np.array([isqrt(x) for x in squares])
        rest = (squares - root.astype(object) ** 2).astype(np.int64)
        length = np.maximum(root + 1, floor := a.get("floor", 0))
        self.lay_words(
            "length", root=root, rest=rest, room=2 * root - rest, short=length - root - 1, past=length - floor
        )

        words = floor_words(int(a["target"]), length)
        low, code, excess, x = self.scaled(words["m"][:, None])
        self.put(x=x, features=self.code.encode((code >> a.get("extra", 3)) - self.code.half), multipliers=words["m"])
        if "gain" in a:
            carry = a["gain"] * length.astype(object) + (1 << CARRY_SHIFT - 1)
            fraction, carry = (z.astype(np.int64) for z in (carry % (1 << CARRY_SHIFT), carry >> CARRY_SHIFT))
            over = np.maximum(carry - (1 << a.get("carry", CARRY_BITS)) + 1, 0)
            self.put(carry=carry - over)
            self.lay_words("scale", **words, fraction=fraction, carry=carry - over, over=over)
            self.lay("code", code=code)
            self.lay("table", low=low, top=code >> bits - a["top"], excess=excess)
        else:
            self.lay_words("scale", **words)
        if "sigmoid" in a:
            self.route(x)

    def route(self, x):
        a, logits = self.args, self.sums(x, "router") + np.array(self.args.get("bias", 0))
        top, expert, number = logits.max(1, keepdims=True), logits.argmax(1)[:, None], np.arange(logits.shape[1])
        self.lay_words(
            "choice", gap=len(number) * (top - logits) + number - expert, hot=1 * (number == expert), expert=expert
        )
        planes = curve_planes(a["sigmoid"], top)
        self.lay_words("share", planes)
        share = curve_value(a["sigmoid"]["forms"][0], planes)
        n = (self.routed(share, x) >> a["share_bits"] + self.routed_cut) - self.routed_code.half
        self.put(
            logits=logits.reshape(-1, 32, len(number)).swapaxes(1, 2),
            experts=expert,
            shares=share,
            routed_features=self.routed_code.encode(n),
        )

    def inner_table(self):
        low, code, excess, x = self.scaled(self.rows("multipliers"))
        self.put(x=x)
        self.lay(
            "table",
            low=low,
            code=code,
            excess=excess,
            routed="shares" in self.bufs and self.routed(self.rows("shares"), x),
        )

    def features(self):
        table, code = self.args["tables"]["code"], self.code
        planes = ends.planes_of(
            self.bufs["code"],
            self.bufs["features"].size // code.features * code.inputs,
            sum(table["fields"].values()),
            table["slots"],
        )
        n = (
            ((1 << np.arange(code.bits)) @ planes[self.args["first"] :][: code.bits])
            .reshape(-1, table["skip"], table["slots"], 32)
            .swapaxes(1, 2)
        )
        self.put(features=code.encode(n.reshape(self.tokens, -1) - code.half))

    def head_input(self):
        n = self.rows("x") + 3 >> 3
        n[:, -32:] = self.args.get("ones", n[:, -32:])
        self.put(out=n)

    def normed(self, name, sums):
        return sums

    def scores(self, products):
        return self.args.get("boost", 1) * products

    def project(self):
        a, positions, rest = self.args, self.config["positions"], {}
        finer = {"q": 0, "k": 0, "v": finer_v(a)}
        sums = {
            name: (
                self.sums(self.rows("x" if finer[name] else "features"), f"w{name}")
                if f"w{name}" in self.bufs
                else self.rows(f"{name}_sum")
            )
            for name in "qkv"
        }
        position = np.arange(positions) - self.starts()
        for name in "kv":
            sums[name][position.ravel() == 0] = self.bufs[f"first_{name}"] << finer[name]
        for name in "qk":
            y = self.normed(name, sums[name]).reshape(self.tokens // positions, positions, -1, 2, HEAD // 2)
            if a["rotary"]:
                cos, sin = (
                    np.reshape(
                        self.bufs.get(f, np.resize(self.config[f], self.config["longest"] * HEAD // 2)),
                        (self.config["longest"], -1, 1, HEAD // 2),
                    ).take(range(y.shape[2]), 1, mode="wrap")[position]
                    for f in ("cos", "sin")
                )
                y = cos * y + sin * np.stack([-y[..., 1, :], y[..., 0, :]], -2)
            value, rest[name] = rounded(np.reshape(a[name]["scale"], (-1, 1, HEAD // 2)) * y, a[name]["shift"])
            self.put(**{name: value, f"{name}_sum": sums[name]})
        half = 1 << a["v"]["bits"] - 1
        y, low = rounded(sums["v"], a["v"]["shift"] + finer["v"])
        code, excess = clamp(y + half, a["v"]["bits"], a["v"]["top"])
        self.put(v=code - half, v_sum=sums["v"])
        self.lay("queries", rest=rest["q"])
        self.lay("keys", rest=rest["k"], low=low, code=code, excess=excess)

    def attend(self):
        a, n, heads = self.args, self.config["positions"], self.config["key_heads"]
        q, k, v = (
            self.bufs.get(role, self.bufs["k"]).reshape(self.tokens // n, n, -1, heads, HEAD).transpose(0, 2, 3, 1, 4)
            for role in "qkv"
        )
        scores, later = self.scores(times(q, k)), np.triu(np.ones((n, n), np.int64), 1)
        hidden = later + ends.unseen(self.starts(), self.bufs.get("last"))[:, None, None]
        top = np.where(hidden, -a["bound"], scores).max(-1, keepdims=True)
        gap = np.where(hidden, a["ceiling"], top) - scores
        planes = curve_planes(a["exp"], gap)
        coarse, fine = (curve_value(form, planes) for form in a["exp"]["forms"])
        P, at_top = coarse * fine, 1 * (gap == 0)

        def tiles(x):
            """To (slot, tile, query, head, key), with the tiles of the triangle row after row."""
            x = x.reshape(len(x), -1, n // 32, 32, n // 32, 32).transpose(0, 2, 4, 3, 1, 5)
            return x[(slice(None), *layout.tiles(self.config))]

        self.put(coarse=tiles(coarse), fine=tiles(fine), P=tiles(P), at_top=tiles(at_top))
        self.lay("scores", map(tiles, planes))

        self.average(top, at_top.sum(-1, keepdims=True), P.sum(-1, keepdims=True), times(P, v.swapaxes(-1, -2)))

    def coarser(self):
        """On a row's sums."""
        return 1

    def average(self, *by_row):
        a, c = self.args, self.coarser()
        top, ties, total, mix = (x.transpose(0, 3, 1, 2, 4).reshape(self.tokens, len(a["scale"]), -1) for x in by_row)
        words = floor_words(2 * np.array(a["scale"], total.dtype)[:, None] + (0 if a.get("down") else c * total), 2 * c * total)
        y = (c * words["m"]).astype(object) * mix + (1 << a["shift"] - 1)
        o, low = (y >> a["shift"]).astype(np.int64), (y % (1 << a["shift"])).astype(mix.dtype)
        self.put(mix=mix, o=o - 128)
        self.lay_words("heads", top=top + a["bound"], ties=ties - 1, **words)
        self.lay("code", code=o + (0 if a.get("signed") else 1 << 15))
        self.lay("table", low=low)

    def output(self):
        self.put(out=self.rows("carry") * self.rows("x") + self.args["weight"] * self.sums(self.rows("o") + 128, "wo"))

    def half(self, a, name, g, u):
        steps, groups = Steps(a["stages"]), a["groups"]
        x = g * np.repeat([group["gate"] for group in groups], GROUP)
        first, second, line = (np.hstack(parts) for parts in zip(*map(steps.forms, groups, np.hsplit(x, len(groups)))))
        h, rest = rounded((s := first * second + line) * u, a["shift"])
        if "places" in self.bufs:  # of a copy
            group, token = np.divmod(
                np.atleast_2d(self.bufs["places"]).astype(int), own := self.tokens // self.config["cards"]
            )
            first, second, s, h = (
                y.reshape(self.tokens, -1, GROUP)[token + np.c_[: self.tokens : own], group]
                for y in (first, second, s, h)
            )
        self.put(**{name + "a": first, name + "b": second, name + "s": s, name + "h": h})
        if name + "table" in self.bufs:  # Its places go by group, then by token.
            widths = self.args["tables"][name + "table"]["fields"]
            self.lay(
                name + "table",
                **{
                    key: (y % (1 << widths[key])).reshape(self.config["cards"], -1, len(groups), GROUP).swapaxes(1, 2)
                    for key, y in (steps.fields(x) | {"rest": rest}).items()
                },
            )
        return h

    def activate(self):
        for a, name in zip(self.args["halves"], ("", "routed_")):
            self.half(a, name, self.rows(name + "gate_sums"), self.rows(name + "u"))

    def neurons(self):
        out = self.args["keep"] * self.rows("before")
        for a, name in zip(self.args["halves"], ("", "routed_")):
            experts = self.rows("experts")[:, 0] if name else np.zeros(self.tokens, int)

            def sums(x, role):
                w = self.bufs[name + role].reshape(self.config["experts"] if name else 1, -1, x.shape[1])
                y = np.empty((self.tokens, w.shape[1]), np.int64)
                for e in np.unique(experts):
                    y[experts == e] = times(x[experts == e], w[e])
                return y

            x = self.rows(name + "features")
            if a.get("sum", 0) > holds(3):
                x = [1, 128] @ x.reshape(self.tokens, 2, -1)
            g, u = sums(x, "gate"), sums(x, "up")
            self.put(**{name + "gate_sums": g, name + "u": u})
            h = self.half(a, name, g, u)
            h[:, -GROUP:] *= a.get("loud", 1)
            out += a["weight"] * sums(h, "down")
        self.put(out=out)

    def gauge(self):
        a = self.args
        self.put(
            out=np.reshape(a["gauge"], (a["features"], -1)) @ self.bufs["in"].reshape(-1, a["features"], a["length"])
        )

    def gram(self):
        a = self.args
        y = (
            np.reshape(a["gauge"], (a["features"], -1)) @ self.bufs["in"].reshape(-1, a["features"], a["length"])
        ).reshape(-1, GROUP, a["features"] * a["length"])
        self.put(out=times(y, y))

    def root(self):
        unit, matrix = 1 << self.args["bits"], (self.bufs["matrix"] + PRIME // 2) % PRIME - PRIME // 2
        root = np.linalg.cholesky(matrix.astype(float).reshape(-1, HEAD, HEAD) + np.eye(HEAD) * unit)
        self.bufs["out"][:] = (np.rint(root).astype(np.int64) + unit).ravel().tolist()


class WideCall(Call):
    """Those of the wide frame (wide.py). They ignore the arguments that only say which weights are zero or repeated."""

    def ones(self):
        self.bufs["out"].reshape(self.tokens, len(self.args["ones"]), -1)[..., -32:] = np.c_[self.args["ones"]]

    def factor(self, name, squares):
        norm = self.args[f"{name}_norm"]
        squares = squares + int(norm["eps"])
        root = np.frompyfunc(isqrt, 1, 1)(squares)
        self.put(**{f"{name}_roots": np.stack([root, squares - root * root], -1)})
        return (int(norm["target"]) // (root + 1)).astype(np.int64)[..., None]

    def normed(self, name, sums):
        y, n = sums.reshape(self.tokens, -1, HEAD), np.arange(sums.shape[1] // HEAD) // self.args["together"]
        squares = (y.astype(object) ** 2 * np.resize(self.args[f"{name}_norm"].get("weights", 0), y.shape[1:])).sum(-1)
        return self.factor(name, squares @ (1 * (n[:, None] == n))) * y

    def output_factor(self, name, y):
        self.put(second_sums=y)
        return self.factor(name, (y.astype(object) ** 2).sum(1))

    def norms(self):
        root, left = (
            np.concatenate([self.rows(f"{name}_roots") for name in ("q", "k", "o", "down")], 1)
            .reshape(self.tokens, -1, 2)
            .transpose(2, 0, 1)
        )
        self.lay_words(
            "table",
            root=root,
            left=left,
            spare=2 * root - left,
            **floor_words(np.array(self.args["targets"], np.int64), root + 1),
        )

    def scores(self, products):
        n, far = np.arange(self.config["positions"]), self.args["far"]
        far = np.tril(np.array(far + [0] * len(n))[np.maximum(n[:, None] - n, 0)])
        others = products.reshape(-1, 2, len(n), len(n))[:, ::-1].reshape(products.shape)
        return super().scores(products + self.args["joined"] * others) - far

    def output(self):
        o = self.rows("o") + 128
        self.put(
            out=self.rows("carry") * self.rows("x")
            + self.output_factor("o", self.sums(o, "second")) * self.sums(o, "wo")
        )

    def lay_hot(self, role, numbers):
        self.put(**{role + "_list": numbers})
        self.lay_words(role, on=1 * (numbers[..., None] == np.arange(self.args["tables"][role]["slots"])))

    def ranks(self):
        a, c, logits = (
            self.args,
            self.config,
            self.bufs["logits"].reshape(self.tokens // 32, -1, 32).swapaxes(1, 2).reshape(self.tokens, -1),
        )
        (E, most), (G, L) = (c["experts"], a.get("room", c["experts"])), (
            a["tables"]["ranks"]["fields"][name] - more for name, more in (("step", 15), ("level", 0))
        )
        best = logits.max(1, keepdims=True)
        gap = most * (best - logits) + self.number(np.arange(E)) - self.number(logits.argmax(1)[:, None])
        logit = most * (best - a["lift"]) - gap
        planes = curve_planes(a["sigmoid"], logit), curve_planes(a["exp"], gap)
        sigmoid, coarse, fine = (
            curve_value(form, own) for name, own in zip(("sigmoid", "exp"), planes) for form in a[name]["forms"]
        )
        key = ((a["by_sigmoid"] * sigmoid + a["bonus"]).astype(object) << G) - gap
        picks = (-key).argsort(1)[:, : c["ranks"]]
        ranked = lambda x: np.take_along_axis(x, picks, 1)
        self.lay_words("lines", sum(planes, []), margin=key - ranked(key)[:, -1:] + (1 << G + 14))
        self.put(powers=(coarse * fine).reshape(-1, 32, E).swapaxes(1, 2))
        self.lay_hot("picks", self.number(picks))

        sigmoid, power, level = map(ranked, (sigmoid, coarse * fine, logit >> a["sigmoid"]["fields"]["low"] - 16))
        upper, lower = (
            (1 << L + 8) + (NEAR - i) * level[:, None] - (NEAR - 1 + i) * level[:, :2, None] for i in range(2)
        )
        near = (upper | lower) >> L + 8
        self.lay_words("near", upper=upper, lower=lower, on=near)
        score = (a["mix"][0] + a["mix"][1] * sigmoid + a["mix"][2] * power) * (np.arange(c["ranks"]) < a["chosen"])
        powers, scores = (x.sum(1, keepdims=True) for x in (coarse * fine, score))
        total = 0 * score + a["total"][0] + a["total"][1] * powers + a["total"][2] * scores
        total[:, :2] += a["near"] * np.triu(near * power[:, None]).sum(2)
        words = floor_words(score << SHARE_SHIFT, total)
        step = -np.diff(ranked(key), axis=1, append=-1 - (1 << G)) - 1
        for role in "ranks", "shares_words":
            self.lay_words(
                role, step=step, sigmoid=sigmoid, level=level + (1 << L - 1), power=power, score=score, **words
            )
        self.lay_blocks(picks, words["m"])

    def number(self, e):
        return e

    def lay_blocks(self, picks, m):
        a, c = self.args, self.config
        shares = np.zeros((self.tokens, c["neurons"] // c["block"]), int)
        addresses = shares + c["shelves"] * SHELF - 1
        for run in a["runs"]:
            first, count = run["first"] // c["block"], -(-run["count"] // c["block"])
            addresses[:, first : first + count] = np.array(run["addresses"])[picks[:, run["rank"]], None] + np.arange(
                count
            )
            shares[:, first : first + count] = m[:, run["rank"], None]
        self.lay_hot("shelves", addresses // SHELF)
        self.lay_hot("spots", addresses % SHELF)
        self.put(shares=shares, addresses=addresses)

    def neurons(self):
        a, block, addresses = self.args, self.config["block"], self.rows("addresses")
        visits = [
            (addresses[:, b] == e, slice(b * block, (b + 1) * block), e)
            for b in range(addresses.shape[1])
            for e in np.unique(addresses[:, b])
        ]

        def sums(role):
            y, x = self.sums(self.rows("features"), role), self.rows("routed_features")
            for tokens, neurons, e in visits:
                y[tokens, neurons] += times(x[tokens], self.bufs["routed_" + role].reshape(-1, block, x.shape[1])[e])
            return y

        self.put(gate_sums=(g := sums("gate")), u=(u := sums("up")))
        h = self.half(half := a["halves"][0], "", g, u)
        factor = self.output_factor("down", self.sums(h, "second_down"))
        h = h * np.repeat(half["counts"], GROUP)
        out = a["keep"] * self.rows("before") + a["aside"] * self.rows("aside") + factor * self.sums(h, "down")
        down = self.bufs["routed_down"].reshape(-1, out.shape[1], SHELF, block)
        for tokens, neurons, e in visits:
            out[tokens] += self.rows("shares")[tokens, neurons.start // block, None] * times(
                h[tokens, neurons], down[e // SHELF, :, e % SHELF]
            )
        self.put(out=out)


def call(name, args, bufs, config):
    if "warmth" in config and name.startswith("ints_"):
        extra("functions.planes.model").call(name, args, bufs, config)
    elif name.startswith("ints_"):
        getattr((WideCall if "block" in config else Call)(args, bufs, config), name[5:])()
    else:
        ends.call(name, args, bufs, config)
