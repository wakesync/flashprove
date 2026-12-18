# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of long requests in Python, where they differ from those of ../ints."""

import numpy as np

from functions.ends import model as ends
from functions.ints.model import Call, times
from functions.ints.settings import HEAD, curve_planes, curve_value


class LongCall(Call):
    """Those of long requests (WHOLE.md)."""

    def heads(self, x, depth=HEAD):
        """To (slot, query, key head, position, coordinate)."""
        n = self.config["positions"]
        return x.reshape(self.tokens // n, n, -1, self.config["key_heads"], depth).transpose(0, 2, 3, 1, 4)

    def normed(self, name, sums):
        if self.args["rotary"] or name != "q":
            return sums
        c = self.config
        at = np.arange(self.tokens) % c["positions"] + c.get("warm_from", 1)
        return sums * np.take(c["warmth"], at // c["chunk"])[:, None]


class SpreadCall(LongCall):
    """Those of requests that are spread over the cards."""

    def starts(self):
        """Only the first card's first rows begin a request. The angles repeat with the chunk, so any other chunk will do."""
        return super().starts() + self.config["positions"] * (
            np.arange(self.tokens).reshape(-1, self.config["positions"]) >= self.tokens // self.config["cards"]
        )

    def turned(self, x):
        """From (card, slot, position, query, home) to (home, slot, card, position, query)."""
        c = self.config
        return x.reshape(
            c["cards"], c["slots"], c["positions"], -1, c["cards"], c["key_heads"] // c["cards"] * HEAD
        ).transpose(4, 1, 0, 2, 3, 5)

    def cross(self):
        for name in "qkv":
            sums = self.sums(self.rows("features"), f"w{name}")
            if name != "q":
                sums[: self.tokens // self.config["cards"] : self.config["positions"]] = self.bufs[f"first_{name}"]
            self.put(**{f"{name}_sum": self.turned(sums)})

    def back(self):
        table, o = self.args["tables"]["code"], self.bufs["o"]
        code = (
            ((1 << np.arange(16)) @ ends.planes_of(self.bufs["code"], o.size, 16, table["slots"]))
            .reshape(-1, table["skip"], table["slots"], 32)
            .swapaxes(1, 2)
        )
        self.turned(o)[:] = code.reshape(self.turned(o).shape) - (1 << 15) - 128


class WholeCall(LongCall):
    """Those that weigh each chunk's keys as short requests do, and join the chunks (whole.py)."""

    def chunks(self, role, depth=HEAD):
        """To (chunk, slot, query, key head, position, coordinate)."""
        x = self.heads(self.bufs[role], depth)
        return np.moveaxis(x.reshape(*x.shape[:3], -1, self.args["chunk"], depth), 3, 0)

    def entries(self, piece):
        """The chunks of their queries and of their keys."""
        if "own" in piece:
            return [np.arange(*piece["own"])] * 2
        run, pair = np.divmod(np.arange(*piece["pairs"]), (n := self.within()) * (n - 1) // 2)
        return n * run + np.array(np.tril_indices(n, -1))[:, pair]

    def within(self):
        """So many are joined."""
        return self.args.get("within", self.config["positions"] // self.args["chunk"])

    def products(self, piece):
        """The scores, and whether a key is seen."""
        rows, columns = self.entries(piece)
        return Call.scores(self, times(self.chunks("q")[rows], self.chunks("k")[columns])), np.tri(
            self.args["chunk"], dtype=bool
        ) | ("own" not in piece)

    def weights(self, piece, top):
        scores, seen = self.products(piece)
        gap = np.where(seen, top, self.args.get("ceiling", 0)) - scores
        planes = curve_planes(self.args["exp"], gap)
        return gap, planes, *(curve_value(form, planes) for form in self.args["exp"]["forms"])

    def sums_of(self, piece, P):
        return P.sum(-1, keepdims=True), times(P, self.chunks("v")[self.entries(piece)[1]].swapaxes(-1, -2))

    def by_spans(self, x):
        """To (slot, entry, span, query, key head, position, coordinate)."""
        return x.reshape(*x.shape[:4], -1, 32, x.shape[-1]).transpose(1, 0, 4, 2, 3, 5, 6)

    def best(self, piece):
        scores, seen = self.products(piece)
        return np.where(seen, scores, -self.args["bound"]).max(-1, keepdims=True)

    def octaves(self, gap):
        """By so many a chunk's top is lowered, if its best key lies so far under the row's."""
        return np.maximum(gap - 1, 0) >> self.args["exp"]["cell"] + 1

    def lowered(self, e):
        """A chunk's weight, and the words that spell e."""
        weights = self.args["join"]["weights"]
        return np.take([*weights, 0], e.clip(max=(n := len(weights)))), {
            "hot": (1 << e.clip(max=n)) % (1 << n),
            "dead": 1 * (e >= n),
            "over": (e - n).clip(0),
        }

    def first_rows(self):
        """Their tops, marks and sums, by segments. They see one triangle."""
        a, piece = self.args, {"own": [0, 1]}
        first = WholeCall(a | {"chunk": a["from"]}, self.bufs, self.config)
        gap, _, coarse, fine = first.weights(piece, top := first.best(piece))
        sums = (a["join"]["weights"][0] * x.astype(object) for x in first.sums_of(piece, coarse * fine))
        return [np.split(x[0], a["from"] // a["chunk"], 3) for x in (top, (gap == 0).sum(-1, keepdims=True), *sums)]

    def attend(self):
        """The pass."""
        a = self.args
        pieces = a.get("pieces", [{"own": [0, self.config["positions"] // a["chunk"]]}])
        best, shape = [self.best(piece) for piece in pieces], self.chunks("q").shape
        row_top = np.full((*shape[:-1], 1), -a["bound"])
        for piece, x in zip(pieces, best):
            np.maximum.at(row_top, self.entries(piece)[0], x)
        sums = [np.zeros(x, object if "join" in a else np.int64) for x in (row_top.shape, row_top.shape, shape)]
        for row, x in zip((row_top, *sums), self.first_rows() if "from" in a else ()):
            row[: len(x)] = x
        self.put(row_top=row_top.transpose(1, 0, 4, 2, 3, 5))
        for i, (piece, x) in enumerate(zip(pieces, best)):
            top, G = row_top[rows := self.entries(piece)[0]], 1
            if "join" in a:
                e, octave = self.octaves(top - x), 2 << a["exp"]["cell"]
                top, (G, words) = top - e * octave, self.lowered(e)
            gap, _, coarse, fine = self.weights(piece, top)
            tops = (gap == 0).sum(-1, keepdims=True)
            if "join" in a:
                words |= {"tops": tops, "more": (gap <= octave).sum(-1, keepdims=True) - 1}
                self.lay(f"tops{i}", **{name: self.by_spans(x) for name, x in words.items()})
                self.put(**{f"top{i}": self.by_spans(top)})
            for row, x in zip(sums, (tops, *(G * x.astype(sums[0].dtype) for x in self.sums_of(piece, coarse * fine)))):
                np.add.at(row, rows, x)
        self.average(*(np.concatenate(x, 3) for x in (row_top, *sums)))

    def coarser(self):
        if "join" not in self.args:
            return 1
        a, t = self.args, np.arange(self.tokens) % self.config["positions"]
        first = (t % (self.within() * a["chunk"]) < a["chunk"]) | (t < a.get("from", 0))
        return np.where(first, 1 << self.args["join"]["finer"], 1)[:, None, None]

    def scores(self):
        """A piece of the table."""
        a, spans = self.args, self.args["chunk"] // 32
        rows, columns = np.tril_indices(spans) if "own" in a else np.indices((spans, spans)).reshape(2, -1)[::-1]
        if "join" in a:
            top = np.zeros(self.chunks("q")[self.entries(a)[0], ..., :1].shape, np.int64)
            self.by_spans(top)[:] = self.bufs["top"].reshape(self.by_spans(top).shape)
        else:
            top = self.chunks("row_top", 1)[self.entries(a)[0]]

        def tiles(x):
            x = x.reshape(*x.shape[:2], -1, spans, 32, spans, 32).transpose(1, 0, 3, 5, 4, 2, 6)
            return x[:, :, rows, columns]

        gap, planes, coarse, fine = self.weights(a, top)
        self.put(coarse=tiles(coarse), fine=tiles(fine), P=tiles(coarse * fine), at_top=tiles(gap == 0))
        self.lay("scores", map(tiles, planes))
        if "mix" in self.bufs:
            total, mix = self.sums_of(a, coarse * fine)
            self.put(total=self.by_spans(total), mix=mix.transpose(1, 0, 4, 2, 3, 5))


def by_heads(name, args, bufs, config):
    """Each card runs the call on its own heads of whole requests."""
    cards, n, heads = config["cards"], config["cards"] * config["positions"], config["key_heads"] // config["cards"]
    config = (
        config
        | {"cards": 1, "positions": n, "longest": n, "key_heads": heads}
        | {f: np.resize(config[f], n * HEAD // 2) for f in ("cos", "sin")}
    )
    for card in range(cards):

        def own(a, key, each=1):
            return (
                a | {key: np.reshape(np.array(a[key], object), (-1, cards, heads * each))[:, card].ravel().tolist()}
                if len(a.get(key, ())) > 1
                else a
            )

        local = own(args, "scale") | {x: own(args[x], "scale", HEAD // 2) for x in "qk" if x in args}
        getattr(WholeCall(local, {role: x.reshape(cards, 1, -1)[card] for role, x in bufs.items()}, config), name)()


def in_order(name, args, bufs, config):
    """For spread requests, as if one card had them all. Only the first card gets the score."""

    def turned(role):
        x, slots = bufs[role], (
            bufs[role].shape[1] // args["rows"]
            if role == "next"
            else args.get("slots") or min(a.shape[1] for a in bufs.values() if len(a) == cards) // args["rows"]
        )
        return x.reshape(cards, slots, -1).swapaxes(0, 1)

    cards = max(map(len, bufs.values()))
    whole = {
        role: turned(role).reshape(1, -1)
        for role, x in bufs.items()
        if len(x) == cards and role not in ("score", "question", "exponents")
    }
    if "score" in bufs:
        bufs["score"][1:] = 0
    ends.call(
        name,
        args | {"rows": cards * args["rows"]},
        {role: x[:1] for role, x in bufs.items()} | whole,
        config | {"spread": False},
    )
    for role, x in whole.items():
        turned(role)[:] = x.reshape(turned(role).shape)


def call(name, args, bufs, config):
    if "spread" in config and "spread" in args.get("far", ()):
        return by_heads(name[5:], args, bufs, config)
    getattr((SpreadCall if "spread" in config else LongCall)(args, bufs, config), name[5:])()
