# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""An expert block's rules. See FUNCTION.md."""

import numpy as np

from functions.super.format import *
from functions.super.gadgets import Divide
from functions.super.recipes import split
from plan.function import axes


class Experts:
    hashes_totals = True

    def experts_axes(self):
        """Returns the axes of each kind of block's weights."""
        c, D = self.config, self.D
        self.pick, self.owner = axes(pick=c["chosen"]), self.F.another_card("owner")
        self.L = L = axes(quarter=4), *split("latent", c["latent"] // 4, 2, 2, 32)
        self.N, self.S = N, S = split("n", c["neurons"], 12, 32), split("s", c["shared"], 8, 8, 32)
        self.E = E = axes(home=c["cards"], expert=c["experts"] // c["cards"])
        own, self.strand = (self.owner, E[1]), axes(strand=5)
        shapes = dict(
            router=(E, D),
            router_scale=E,
            bonus=E,
            expert_scale=E,
            latent=(L, D),
            grade=(own, N),
            down=(own, self.strand, L[1:], N),
            routed_out=(D, L),
            shared_up=(S, self.W),
            shared_down=(D, S),
            shared_down_scale=D,
        )
        return {
            kind: shapes | {up: (own, N, (byte, *L))} for (kind, up), byte in zip(UPS.items(), (self.two, self.W[0]))
        }

    def unbraided(self, sums):
        return (self.F.public((self.L[0], self.strand), BRAID.matrix) * sums).sum(self.strand)

    def route(self, stream, w, latent):
        """Returns the chosen experts as one-hots, their shares, and both as notes."""
        F, E, pick, on, n = self.F, self.E, self.pick, self.word_axes(self.pick), self.pick.size

        def by_expert(a):
            return a.reshape(*a.shape[:-2], -1)

        with self.calling("route", None, w, "router bonus", stream=stream):
            t = self.words("table", E, {"sigmoid": SIGMOID, "margin": MARGIN + 1}, hashed=False)
            score = t.store("score", t.sigmoid(self.times(stream, w, "router")), SIGMOID.unit + 1)
            key = self.most(E) * (score + 2**BONUS * w["bonus"]) - self.count(E)
            edge = self.words("words", (), {"edge": MARGIN + 1})
            edge.lay(lambda key: {"edge": np.sort(by_expert(key))[..., -n] + 2**MARGIN}, key, over=E)
            chosen = t.hold("margin", key - (edge.edge - 2 ** (MARGIN + 1)))[-1]
            choice = F.note(
                "choice",
                on,
                chosen,
                self.count(pick),
                over=E,
                fill=lambda c, k: (by_expert(c).cumsum(-1) <= by_expert(k)).sum(-1),
            )
        hots, _ = self.one_hots("choice", choice, pick, E)
        F.rule((hots[0] * hots[1]).sum(pick) - chosen)

        with self.calling("shares", None, w, "expert", choice=choice, score=score, step=latent.note):
            s = self.words("words", pick, {"score": SIGMOID.unit + 1, "scale": EXPERT_SCALE + 1, "share": SHARE})
            own = s.hold("score", (hots[0] * hots[1] * score).sum(E))
            scale = s.hold("scale", (hots[0] * hots[1] * w["expert_scale"]).sum(E) + 2**EXPERT_SCALE) - 2**EXPERT_SCALE
            ratio = self.words("ratio", (), Divide(RATIO_BITS, SIGMOID.unit + 5))(
                2**RATIO * (latent.step * latent.step), own.sum(pick)
            )
            share = s.share(own * scale * ratio)
            return hots, share, {"choice": choice, "share": F.note("share", on, share, bits=23)}

    def experts(self, stream, w):
        up = UPS[self.kind]
        with self.calling("latent", None, w, "latent", stream=stream.x):
            latent = self.new_row(LATENT, LATENT_BOX, self.times(stream.x, w, "latent"), self.L)
            row = self.latent_features(latent, up)
        hots, share, notes = self.route(stream.x, w, latent)
        with self.calling("routed", None, w, "grade down", w_up=w[up], latent=row, **notes):
            hot = (hots[0] * hots[1]).at({self.E[0]: self.owner})
            h = self.wide("table", (self.pick, self.N), ROUTED)(self.times(hot * row, w, up))
            total = (share * self.times(hot * h * w["grade"], w, "down")).sum(self.pick)
            t = self.wide("total", self.L, GATHERED, hashed=self.hashes_totals)
            gathered = t.store("gathered", t(self.unbraided(total)), GATHERED.bits)
        with self.calling(
            "after_experts",
            None,
            w,
            "shared_up shared_down routed_out",
            args={"kind": self.kind},
            stream=stream.features,
            x=stream.x,
            old_step=stream.note,
            in_routed_out=gathered,
        ):
            h = self.wide("table", self.S, SHARED)(self.times(stream.features, w, "shared_up"))
            update = self.times(gathered, w, "routed_out") + self.times(h, w, "shared_down")
            return self.ended(w, update)

    def latent_features(self, latent, up):
        return self.features(latent, self.shapes[self.kind][up][-1], LATENT_CODES[up])
