# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hybrid function's calls on experts, against its model. Run it as exact_linear.py."""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import exact_linear as linear
from exact_linear import KINDS, cards, config, mode, rng
from functions.exact.frame import pieces
from functions.hybrid import format as f
from functions.hybrid import model

timed = mode == "time"
tokens, picks, groups = (13312, (22, 24), 9) if timed else (64, (3, 5), 3)
held, D, L, A, S, X = (
    ((64, 80), (4096, 4608), (1024, 1152), (2688, 2816), (5376, 5632), (8192, 9216))
    if timed
    else ((5, 6), (264, 384), (72, 128), (136, 384), (200, 256), (256, 384))
)
seats = -(-held[1] * cards // 128) * 128
linear.tokens, linear.calls = tokens, model
config |= f.config() | {
    "positions": tokens,
    "width": D[1],
    "pool": held[1] * cards,
    "chosen": picks[1],
    "latent": L[1],
    "picked": A[1],
    "shared": S[1],
    "groups": groups,
    "alike": [],
}


class Case(linear.Case):
    def experts(self, rows, columns, each=True):
        """The last seats of each card are empty."""
        name = self.matrix(rows, columns, held[1])
        own = config["padding"][name]
        own["blocks"] = [(b if i % held[1] < held[0] else -1) for i, b in enumerate(own["blocks"])]
        if not timed:
            self.data[name].reshape(len(own["blocks"]), -1)[np.array(own["blocks"]) < 0] = 0
        return name

    def given(self, x, kind="int", each=False):
        name = self.buffer(kind, x.size // cards**each, each)
        self.data[name][:] = x.reshape(self.data[name].shape)
        return self.fetch(name, self.data[name])

    def factors(self, x, n):
        m, e = np.frexp(((model.floats(self.data[x], n) ** 2).mean(1) + 1e-4) ** -0.5)
        return self.given(np.ldexp(m, f.NORM_BITS) + 65536 * (e - f.NORM_BITS - f.NORM_GRID), "list", True)

    def site(self, prefix, site, sizes, out=True):
        roles = {role: b for role, b in super().site(prefix, site, sizes).items() if out or not role.endswith("out")}
        if sizes[0] + 128 <= sizes[1]:
            config["alike"].append(
                {
                    "buffers": [b.removesuffix("/codes") for role, b in roles.items() if "out" not in role],
                    "row": sizes[1],
                    "live": -(-sizes[0] // 128) * 128,
                }
            )
        return roles

    def __init__(self, kind):
        self.kind, self.lines, self.data, self.sites = kind, [], {}, {}
        M, call, pool, live = self.matrix, self.call, held[1] * cards, np.arange(32) < picks[0]
        x, g = M([tokens] * 2, D, 1), M([tokens] * 2, X, 1)
        n = {"in": x, "gain": M((1, 1), D), "factor": self.factors(x, D[1])}
        bonus = pieces(KINDS[kind]((pool, 100))[:, 0], 4)
        bonus[np.arange(pool) % held[1] >= held[0]] = [*pieces(model.floats(bonus, 4).sum(1).min(), 3), 0xC000]
        words = {"bonus": self.given(bonus), "live": self.given(pieces(live)), "scale": self.given(pieces(5 * live))}
        lists = {name: self.buffer("list", tokens * picks[1]) for name in ("choice", "share")}
        tables = {
            role: self.buffer("planes", tokens * count)
            for role, count in (("words", 160), ("pick_words", 16 * picks[1]))
        }
        call(
            "experts_rank",
            n | words | {"sorter": M([pool] * 2, D)},
            lists
            | tables
            | {"picks": self.buffer("planes", tokens // 32 * picks[1] * (pool + -pool % 4))}
            | self.site("score_", "sigmoid", [seats] * 2, False)
            | self.site("rank_", "rank", [seats] * 2, False)
            | self.site("share_", "share", [128] * 2, False),
        )
        if "abroad" in sys.argv:  # Every live pick is on the next card.
            next_card = held[1] * np.c_[1 : cards + 1][..., None]
            choice = (rng.random((cards, tokens, held[0])).argsort()[..., : picks[1]] + next_card) % pool
            lists["choice"] = self.given(np.where(live[: picks[1]], choice, pool - 1), "list", True)
        a = call(
            "experts_shared",
            n | {"latent_in": M(L, D), "shared_up": M(S, D), "latent_gain": M((1, 1), D), "shared_gain": M((1, 1), D)},
            self.site("latent_", "latent", L) | self.site("shared_", "shared", S, False),
        )
        h = call(
            "experts_picked",
            {"in": a["latent_out"], "picked_up": self.experts(L, A), "choice": lists["choice"]},
            self.site("", "picked", ((picks[0] - 1) * A[1] + A[0], picks[1] * A[1]), False),
        )
        y = call(
            "experts_gather",
            {"in_cells": h["cells"], "picked_down": self.experts(A, L)} | lists,
            self.site("", "gathered", L),
        )
        call(
            "hybrid_add",
            {
                "stream": x,
                "latent_in": y["out"],
                "latent_weights": M(D, L),
                "shared_cells": a["shared_cells"],
                "shared_weights": M(D, S),
                "shared_lift": self.given(pieces([0.047] * 32)),
            },
            self.site("", "wide_stream", D),
            site="wide_stream",
            parts=["latent_", "shared_"],
        )
        scan = {
            "scan_in": g,
            "scan_gain": M((1, 1), X),
            "scan_factor": self.factors(g, X[1] // groups),
            "scan_weights": M(D, X),
        }
        more = {} if timed else {"in": x, "weights": M(D, D)}
        call(
            "hybrid_add",
            {"stream": x} | scan | more,
            self.site("", "normed_stream", D),
            site="normed_stream",
            parts=["scan_", *[""] * bool(more)],
        )


linear.run(Case)
