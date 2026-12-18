# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of far.py in Python. They follow functions/planes/model.py."""

import numpy as np

from functions.ints.joined import WARMTH_BITS
from functions.ints.model import times
from functions.ints.settings import HEAD, curve_planes, curve_value
from functions.menu.deal import chunks_of, piece_of
from functions.menu.far import step_of
from functions.menu.folded import tiles


def dealt(config, piece):
    return piece_of(config["cards"], config["dealt"], config["join"].get("parts", 1), piece)


def gather(args, bufs, config):
    parts, (_, card, slot) = config["join"].get("parts", 1), dealt(config, args["piece"])
    for role in bufs.keys() & {"k", "v"}:
        own = bufs["in_" + role].reshape(config["cards"], 2, parts, -1)[card, slot, args["piece"] % parts]
        bufs[role][:] = own.reshape(bufs[role].shape)


def steps_under(behind, step):
    return np.maximum(behind - 1, 0) // step


class Reaching:
    """It goes above model.Call."""

    def chunks(self):
        """For each token."""
        return np.repeat(chunks_of(self.config["cards"], self.config["dealt"]), self.config["positions"])

    def starts(self):
        """Only a request's first chunk begins it. The angles repeat with the chunk."""
        n = self.config["positions"]
        return n * (self.chunks() > 0).reshape(-1, n)

    def normed(self, name, sums):
        if name != "q":
            return sums
        n = self.config["positions"]
        heat = self.chunks() + (np.arange(len(sums)) % n + self.config["warm_from"]) // n
        return sums * (1 << WARMTH_BITS if self.args["rotary"] else np.take(self.config["warmth"], heat)[:, None])

    def heads(self, role, depth=HEAD):
        """To (card and slot, query, key head, row, coordinate)."""
        c = self.config
        x = self.bufs[role].reshape(2 * c["cards"], -1, depth)
        n = c["positions"] if role == "q" else x.shape[1] // c["key_heads"]
        return x.reshape(len(x), n, -1, c["key_heads"], depth).transpose(0, 2, 3, 1, 4)

    def seats(self, piece):
        """For each segment of the piece, where its queries lie."""
        seats = np.arange(2 * self.config["cards"])
        return seats if piece < 0 else seats // 2 * 2 + np.repeat(dealt(self.config, piece)[0], 2)

    def products(self, piece, k):
        """The scores, and which keys are seen."""
        scores = self.scores_in(piece, times(self.heads("q")[self.seats(piece)], self.heads(k)))
        return scores, np.tri(*scores.shape[-2:], dtype=bool) | (piece >= 0)

    def scores_in(self, piece, products):
        return self.scores(products)

    def weights(self, scores, seen, top, own=True):
        """Other keys than its own are taken as later ones."""
        gap = np.where(seen & own, top, self.args.get("ceiling", 0)) - scores
        planes = curve_planes(self.args["exp"], gap)
        return gap, planes, *(curve_value(form, planes) for form in self.args["exp"]["forms"])

    def by_token(self, x):
        return x.transpose(0, 3, 1, 2, 4).reshape(self.tokens, -1)

    def own_segments(self):
        """For each token, that of its chunk in which it lies."""
        n = self.config["positions"]
        return (self.chunks() > 0) * (np.arange(self.tokens) % n // (n // self.config["join"].get("own", 1)))

    def parts(self, piece):
        """For each segment that the piece has side by side: its keys, and the rows that see it."""
        if piece >= 0:
            return [(True, np.ones((1, 1, 1, 1, 1), bool))]
        own = self.own_segments().reshape(-1, 1, 1, self.config["positions"])
        return [(own[..., None, :] == s, own[..., None] >= s) for s in range(self.config["join"].get("own", 1))]

    def by_parts(self, parts):
        return np.stack([self.by_token(x) for x in parts], 1).reshape(self.tokens, -1)

    def coarser(self):
        several = (self.chunks() > 0) & ("top0" in self.bufs) | (self.own_segments() > 0)
        return np.where(several, 1, 1 << self.config["join"]["finer"])[:, None, None]

    def joined(self):
        """The pass."""
        a, (step, fall) = self.args, step_of(self.args["exp"])
        step, live = 1 << step, self.config["join"]["live"]
        last = live // fall  # the last step with a weight
        pieces = {-1: ""} | {i: str(i) for i in range(len(self.bufs)) if f"top{i}" in self.bufs}
        found = {piece: self.products(piece, "k" + x) for piece, x in pieces.items()}
        best = {
            piece: [np.where(seen & keys, x, -a["bound"]).max(-1, keepdims=True) for keys, _ in self.parts(piece)]
            for piece, (x, seen) in found.items()
        }
        row_top = best[-1][0].copy()
        for piece, own in best.items():
            np.maximum.at(row_top, self.seats(piece), np.max(own, 0))
        sums = [np.zeros(x, object) for x in (row_top.shape, row_top.shape, (*row_top.shape[:-1], HEAD))]
        for piece, x in pieces.items():
            laid = []
            for (keys, rows), most in zip(self.parts(piece), best[piece]):
                e = steps_under(row_top[self.seats(piece)] - most, step) * rows
                top, G = row_top[self.seats(piece)] - e * step, (1 << live) >> fall * e.clip(max=last + 1)
                gap, _, coarse, fine = self.weights(*found[piece], top, keys & rows)
                tops, P = (gap == 0).sum(-1, keepdims=True), coarse * fine
                laid.append(
                    {
                        "top": top,
                        "hot": (1 << e.clip(max=last + 1)) % (2 << last) * rows,
                        "dead": 1 * (e > last),
                        "over": (e - last - 1).clip(0),
                        "tops": tops,
                        "more": (gap <= step).sum(-1, keepdims=True) - rows,
                    }
                )
                total, mix = P.sum(-1, keepdims=True), times(P, self.heads("v" + x).swapaxes(-1, -2))
                for row, y in zip(sums, (tops, G * total.astype(object), G * mix.astype(object))):
                    np.add.at(row, self.seats(piece), y)
            words = {name: self.by_parts([own[name] for own in laid]) for name in laid[0]}
            self.put(**{"top" + x if x else "near_top": words.pop("top")})
            self.lay_words("tops" + x if x else "near_tops", **words)
        self.put(row_top=self.by_token(row_top))
        self.average(row_top, *sums)

    def piece(self):
        """Its table of scores, and the sums by segment."""
        piece, c = self.args["piece"], self.config
        (scores, seen), parts, spans = self.products(piece, "k"), self.parts(piece), c["positions"] // 32
        tops = self.bufs["top"].reshape(len(scores), c["positions"], len(parts), -1, c["key_heads"], 1)
        top = sum(keys * x for (keys, _), x in zip(parts, tops.transpose(2, 0, 3, 4, 1, 5)))

        def laid(x):
            """To (card and slot, row, position, fold, head, key)."""
            x = np.broadcast_to(x, scores.shape).reshape(len(scores), -1, spans, 32, scores.shape[-1] // 32, 32)
            if piece >= 0:
                return x.transpose(0, 2, 3, 4, 1, 5)
            rows, columns, _ = tiles(spans)
            return x.transpose(0, 2, 4, 3, 1, 5)[:, rows, columns].swapaxes(2, 3)

        _, planes, coarse, fine = self.weights(laid(scores), laid(seen), laid(top))
        self.put(coarse=coarse, fine=fine, P=coarse * fine)
        self.lay("scores", planes)
        _, _, coarse, fine = self.weights(scores, seen, top)
        P, v = [keys * coarse * fine for keys, _ in parts], self.heads("v").swapaxes(-1, -2)
        self.put(
            total=self.by_parts([x.sum(-1, keepdims=True) for x in P]), mix=self.by_parts([times(x, v) for x in P])
        )


class Turning(Reaching):
    """The calls of far_wide.py. It goes above model.Broad."""

    def starts(self):
        """Positions count in the whole request."""
        n = self.config["positions"]
        return -n * self.chunks().reshape(-1, n)

    def normed(self, name, sums):
        return super(Reaching, self).normed(name, sums) * (1 if self.args["rotary"] else 1 << WARMTH_BITS)

    def project(self):
        c = self.config
        cos, sin = (np.reshape(c[f], (-1, 1, c["positions"], HEAD)) for f in ("cos", "sin"))
        ahead, aside = (np.reshape(c[f], (len(cos), -1, 1, HEAD))[:, : c["dealt"]] for f in ("chunk_cos", "chunk_sin"))
        self.config = c | {
            "cos": cos * ahead - sin * aside,
            "sin": sin * ahead + cos * aside,
            "longest": c["dealt"] * c["positions"],
        }
        super().project()

    def scores_in(self, piece, products):
        if piece < 0:
            return self.scores(products)
        c, (asks, card, slot) = self.config, dealt(self.config, piece)
        n, keys, chunk = c["positions"], products.shape[-1], chunks_of(c["cards"], c["dealt"])
        first = (2 * (piece % c["join"].get("parts", 1)) + np.arange(2)) * keys
        query = n * (chunk[range(len(asks)), asks] - chunk[card, slot])[:, None, None, None] + np.arange(n)[:, None]
        key = first[:, None, None] + np.arange(keys)
        apart = np.where(query // 32 - key // 32 < n // 32, query - key, n - 1)
        others = products.reshape(-1, 2, n, keys)[:, ::-1].reshape(products.shape)
        far = np.array(self.args["far"] + [0] * n)[apart].reshape(-1, 1, 1, n, keys)
        return self.args.get("boost", 1) * (products + self.args["joined"] * others) - far
