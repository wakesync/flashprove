# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The rules of a second half with several experts a token (FUNCTION.md)."""

from dataclasses import replace

import numpy as np

from functions.exact.sites import ROWS, two
from functions.hybrid.experts_format import *
from plan.function import axes
from plan.tensors import flat, size

TOY = {"pool": 8, "chosen": 3, "latent": 128, "picked": 128, "shared": 256}
READERS = {
    "picked": "",
    "shared": "",
    "latent": "picked",
    "sigmoids": "",
    "ranks": "",
    "shares": "",
    "gathered": "",
    "middle": "shared",
}
HASHED = "latent sigmoids ranks shares gathered"
BITS = ("/live",)
WAITS = {"shared_up": 1, "picked_up": 1, "shared_down": 0, "picked_down": 0, "latent_out": 0}


class Experts:
    def experts_axes(self):
        c = self.config
        assert (
            c["chosen"] <= min(c["pool"], PICKS)
            and c["pool"] <= 2**POOL_BITS
            and c["latent"] <= 2**11
            and max(c["picked"], c["shared"]) <= 2**13
        )
        assert not (c["pool"] % (4 * c["cards"]) or (c["latent"] | c["picked"] | c["shared"]) % 128)
        self.P, self.pick = axes(keeper=c["cards"], member=c["pool"] // c["cards"]), axes(pick=c["chosen"])
        self.L = axes(l1=c["latent"] // 128, l2=2, l3=2, l4=32)
        self.A, self.S = axes(a1=c["picked"] // 128, a2=4, a3=32), axes(s1=c["shared"] // 128, s2=2, s3=2, s4=32)
        self.seats, self.turns = axes(place1=-(-c["pool"] // 128), place2=4, place3=32), axes(
            turn1=2, turn2=2, turn3=32
        )

    def experts_shapes(self):
        D, L, own = self.D, self.L, (self.owner, self.P[1])
        return {
            "sorter": (self.P, D),
            "latent_in": (L, D),
            "latent_gain": self.split(D),
            "shared_gain": self.split(D),
        }, {
            "shared_up": (self.S, D),
            "picked_up": ((own, L[:3]), (L[3], self.A)),
            "shared_down": (D, self.S),
            "picked_down": ((own, self.A), L),
            "latent_out": (D, L),
        }

    def experts_words(self):
        return {"bonus": (self.P, self.numbers[1]), "live": self.turns[-1], "scale": self.turns[-1], "lift": self.S[-1]}

    def experts_once(self, key, w):
        if key == "live":  # The first picks are live, as in Once.vocabulary.
            live = self.once.bf16(w, 0, 1, 0)
            self.F.rule(
                (self.F.public(w.axes, [*range(1, 2 * PICKS, 2)]) * live).sum(w.axes)
                - live.sum(w.axes) * live.sum(w.axes)
            )
            self.F.rule(
                (self.F.public(w.axes, [(i == 0) - (i >= self.pick.size) for i in range(PICKS)]) * live).sum(w.axes) - 1
            )
        if key in ("scale", "lift"):
            scale = self.once.bf16(w, 0, 2**SCALE_TOP - 1, -SCALE_GRID)
            self.F.rule(
                scale - (w.commitment[w.name.replace("scale", "live")] if key == "scale" else 1) * scale.at({w.axes: 0})
            )
        return key in ("live", "scale", "lift")

    def rank(self, n, w):
        """Returns the picks' one-hots and shares, and the pass's lists."""
        F, P, pick, seats, turns, pool = self.F, self.P, self.pick, self.seats, self.turns, size(self.P)
        [score], [rank], [share] = (
            self.table(kind + "s", [kind], on) for kind, on in (("sigmoid", seats), ("rank", seats), ("share", turns))
        )
        t, own = self.words("rank", "rank", ""), self.words("pick", "pick", "", pick)
        hot = F.table(
            self.prefix + "picks",
            (self.T[1:3], pick, P[0]),
            P[1],
            self.T[3],
            {"on": 1},
            chunk=(pick, P[0]),
            hashed=True,
            rows=ROWS,
        )
        self.due[self.after("picked")].append(hot)
        self.sites.unhashed.append(hot)
        seated, first = F.map(P, seats, range(pool)), F.public((pick, turns[-1]), np.eye(pick.size, PICKS, dtype=int))
        live, scale = ((first * self.word(key)).sum(turns[-1]) for key in ("live", "scale"))

        score.equals((seated * n.tensor * w["sorter"]).sum(P, self.D))
        edge, spare = t.edge * two(SCORE_GRID) - 2**RANK_TOP, pool % 128 and self.sites.public(
            seats, pool, (1,) * (size(seats) - pool)
        )
        rank.equals(score.value + (seated * (self.word("bonus").sum(self.numbers[1]) - edge)).sum(P) - spare)
        zero, earlier, seat = rank.forms["zero"], axes(earlier=pick.size), (F.public(P, range(pool)) * hot.on).sum(P)
        F.exact(hot.on.sum(P) - 1)
        F.exact(
            seat
            - (F.public((pick, earlier), np.eye(pick.size, k=-1, dtype=int)) * (seat.at({pick: earlier}) + live)).sum(
                earlier
            )
            - own.rise
        )
        F.exact(seat - (pool - 1) * (1 - live) - own.seat)  # So live picks rise, and the others have the last seat.
        F.exact(t.pick("last", [1] * 2**POOL_BITS) - 1)
        F.exact(t.lower + t.spare + 1 - t.last)
        F.exact(
            self.sites.number(zero, seats) - t.lower - t.last * (1 + 2 * t.higher)
        )  # Of the keys on the edge, those up to "last" are chosen.
        F.exact(
            (self.sites.number(hot.on, P) - 2 ** (pool - 1) * (1 - live)).sum(pick)
            - self.sites.number(1 - rank.forms["below"] - zero, seats)
            - t.lower
            - t.last
        )

        lists = {name: F.buffer(self.prefix + "pick_" + name, "list", (self.T, pick)) for name in ("choice", "share")}
        chosen, one = hot.on.hot(P, lists["choice"]), two(-SHARE_GRID - SCORE_GRID)
        F.exact(own.score * two(SCORE_GRID) - (chosen * seated * score.value).sum(P, seats))
        F.exact(t.total - (live * own.score).sum(pick) - two(LEAST - SCORE_GRID))
        F.exact(t.factor * t.total + t.under - one)
        F.exact(t.under + t.over + 1 - t.total)
        turned = first * self.sites.public(turns[:-1], 0, (1,))
        share.equals((turned * scale * t.factor * own.score).sum(pick) * two(SHARE_GRID + SCORE_GRID))
        F.exact(own.share * two(GRID) - (turned * share.value).sum(turns))

        words = {key: self.word(key) for key in ("bonus", "live", "scale")}
        F.call(
            "experts_rank",
            {},
            n.reads | {"sorter": w["sorter"]} | words,
            score.roles("score_")
            | rank.roles("rank_")
            | share.roles("share_")
            | lists
            | {"words": t.table, "pick_words": own.table, "picks": hot},
        )
        return chosen.at({P[0]: self.owner}), own.share * two(GRID), lists

    def squared(self, name, S, rows, features):
        [site] = self.table(name, [name], (rows, features))
        site.equals(S)
        site.value.features, site.value.rows = features, flat((self.T, rows))
        return site

    def experts(self, n, w):
        """Returns the update, and what the pass reads for it."""
        F, D, L, own = self.F, self.D, self.L, (self.owner, self.P[1])
        [site], [total] = self.table("latent", ["latent"], L), self.table("gathered", ["gathered"], L)
        hot, share, lists = self.rank(n, w)
        latent = self.stored(site, (replace(n, gain=w["latent_gain"]).tensor * w["latent_in"]).sum(D))
        shared = self.squared("shared", (replace(n, gain=w["shared_gain"]).tensor * w["shared_up"]).sum(D), (), self.S)
        picked = self.squared("picked", (hot * latent * w["picked_up"]).sum(own, L), self.pick, self.A)
        y = self.stored(total, (share * hot * picked.value * w["picked_down"]).sum(self.pick, own, self.A))
        for call, keys, reads, writes in (
            (
                "shared",
                "latent_in latent_gain shared_up shared_gain",
                n.reads,
                site.roles("latent_") | {"latent_out": latent} | shared.roles("shared_"),
            ),
            ("picked", "picked_up", {"in": latent, "choice": lists["choice"]}, picked.roles()),
            ("gather", "picked_down", picked.roles("in_", "cells") | lists, total.roles() | {"out": y}),
        ):
            F.wait(*(w[key] for key in keys.split() if key in WAITS))
            F.call("experts_" + call, {}, reads | {key: w[key] for key in keys.split()}, writes)
        F.wait(w["shared_down"], w["latent_out"])
        F.short_weights, self.word("lift").grid = (
            *getattr(F, "short_weights", ()),
            "/lift",
        ), -70  # for the kernel's schedule: the lowest limb's top bit
        reads = {
            "latent_in": y,
            "latent_weights": w["latent_out"],
            "shared_weights": w["shared_down"],
            "shared_lift": self.word("lift"),
        } | shared.roles("shared_", "cells")
        return (y * w["latent_out"]).sum(L) + (shared.value * self.word("lift") * w["shared_down"]).sum(self.S), reads
