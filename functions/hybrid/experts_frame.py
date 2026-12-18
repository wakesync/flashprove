# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a block of experts into the frame."""

import math

import numpy as np
import torch

from functions.exact.frame import NOTHING, pieces
from functions.hybrid.experts_format import PICKS


def made_up_experts(width, pool, chosen, latent, picked, shared):
    shapes = {
        "gate.weight": (pool, width),
        "gate.e_score_correction_bias": ("F32", pool),
        "fc1_latent_proj.weight": (latent, width),
        "fc2_latent_proj.weight": (width, latent),
        "shared_experts.up_proj.weight": (shared, width),
        "shared_experts.down_proj.weight": (width, shared),
    }
    for e in range(pool):
        shapes |= {f"experts.{e}.up_proj.weight": (picked, latent), f"experts.{e}.down_proj.weight": (latent, picked)}
    return shapes, {
        "n_routed_experts": pool,
        "num_experts_per_tok": chosen,
        "moe_intermediate_size": picked,
        "moe_latent_size": latent,
        "moe_shared_expert_intermediate_size": shared,
        "routed_scaling_factor": 5.0,
        "mlp_hidden_act": "relu2",
        "norm_topk_prob": True,
    }


class ExpertsFiller:
    def stacked(self, source, key, pool):
        """All experts' matrices, transposed, in one file under FOLDER/stacks. One that is there is taken as it is."""
        first, path = self.read(f"{source}experts.0.{key}_proj.weight"), self.folder / (name := f"stacks/{source}{key}")
        if not path.exists():
            self.write(
                name + ".part",
                torch.stack([self.read(f"{source}experts.{e}.{key}_proj.weight").T for e in range(pool)])
                .view(torch.int16)
                .numpy(),
            )
            path.with_name(path.name + ".part").rename(path)
        x = torch.from_file(str(path), size=pool * first.numel(), dtype=torch.bfloat16)
        self.files[x.data_ptr()] = name
        return x.view(pool, *first.T.shape)

    def lowered(self, name, gain, given, sizes, downs, reach):
        """Writes the gain over a power of two, and returns its square. sizes has each neuron's usual sum, on (expert, neuron), and
        none passes its size times the reach. The power is the least over all sizes, or the nearest toward 1 that loses no bit.
        A checkpoint may give its exponent."""
        e = min(max(math.frexp(sizes.max())[1], -24), 24) if given is None else given
        power = next(
            x for k in range(abs(e), -1, -1) if torch.equal(gain / (x := 2.0 ** math.copysign(k, e)) * x, gain)
        )
        terms = sizes**2 * downs
        faint, usual = (terms * (sizes < power / 2**11)).sum(1).max(), terms.sort().values[
            :, : terms.shape[1] * 15 // 16
        ].sum(1).quantile(0.25)
        assert (
            sizes.max() * reach < power * 2**15 and faint <= usual / 2**12 or self.frame.get("unlike") or self.model.config.get("drawn")
        ), f"{name}: floor or clamp would change this model"
        assert given is None or power == 2.0**given, f"{name} would lose a bit"
        self.put(name, (gain / power)[None], 1, self.frame["width"])
        return power**2

    def lengths(self, source, pool):
        """Of each neuron's up line and down column. They are kept beside the stacks."""
        if not (path := self.folder / f"stacks/{source}lengths").exists():
            torch.stack(
                [
                    x.double().norm(dim=d)
                    for d, key in enumerate(("up", "down"))
                    for x in self.stacked(source, key, pool)
                ]
            ).numpy().tofile(path)
        return torch.from_numpy(np.fromfile(path)).view(2, pool, -1)

    def experts(self, name, source):
        frame, c = self.frame, self.model.config
        width, latent, picked, shared = (frame[key] for key in ("width", "latent", "picked", "shared"))
        pool, picks, scale = (
            (c["n_routed_experts"], c["num_experts_per_tok"], c["routed_scaling_factor"]) if source else (0, 1, 0)
        )
        picks = c["picks_by_layer"][int(name[5:])] if source and "picks_by_layer" in c else picks
        picks = self.pinned(name, "picks", picks, not source, lambda pin, n: pin[0] <= n <= (pin[1] or n), lambda pin: pin[0])
        assert (
            not source
            or c["mlp_hidden_act"] == "relu2"
            and c["norm_topk_prob"]
            and c.get("n_group", 1) == 1 == c.get("n_shared_experts", 1)
        )
        held, own = frame["pool"] // frame["cards"], -(-pool // frame["cards"])
        assert own <= held and picks <= frame["chosen"] and not pieces(scale, 2)[1], "the experts don't fit the frame"
        seats = [
            k * own + e if e < own and k * own + e < pool else -1 for k in range(frame["cards"]) for e in range(held)
        ]
        w = {
            key: self.read(f"{source}{tensor}.weight") if source else NOTHING
            for key, tensor in (
                ("rest/latent_in", "fc1_latent_proj"),
                ("mlp/latent_out", "fc2_latent_proj"),
                ("mlp/shared_up", "shared_experts.up_proj"),
                ("mlp/shared_down", "shared_experts.down_proj"),
            )
        }
        for (key, x), shape in zip(w.items(), [(latent, width), (width, latent), (shared, width), (width, shared)]):
            self.put(f"{name}/{key}", x, *shape)
        self.put(
            name + "/rest/sorter", self.read(source + "gate.weight")[:, None] if source else NOTHING, 1, width, seats
        )
        for key, shape in ("up", (latent, picked)), ("down", (picked, latent)):
            experts = self.stacked(source, key, pool) if source else NOTHING
            self.put(f"{name}/mlp/picked_{key}", experts, *shape, seats)
        gain, routed, own = NOTHING.new_zeros(8), *[(torch.zeros(1, 1), 0, 1)] * 2
        if source:
            gain, (ups, downs) = self.read(source.removesuffix("mixer.") + "norm.weight"), self.lengths(source, pool)
            lines = [(w[key].double() * gain).norm(dim=1) for key in ("rest/latent_in", "mlp/shared_up")]
            routed = ups * lines[0].square().mean().sqrt(), downs, 1.01 * w["rest/latent_in"].numel() ** 0.5
            own = lines[1][None], w["mlp/shared_down"].double().norm(dim=0), len(gain) ** 0.5
        p, q = c["gain_bits_by_layer"][int(name[5:])] if source and "gain_bits_by_layer" in c else (None, None)
        scale *= self.lowered(name + "/rest/latent_gain", gain, p, *routed)
        self.write(name + "/lift", pieces([self.lowered(name + "/rest/shared_gain", gain, q, *own)] * 32))
        bonus = self.read(source + "gate.e_score_correction_bias").float().numpy() if source else np.zeros(1)
        bonus = pieces(np.append(bonus, bonus.min()), 4)
        bonus[-1, 3] = pieces(-2 * bool(source))[0]  # An expert that the model lacks stays under all others.
        self.write(name + "/bonus", bonus[seats])
        self.write(name + "/live", pieces(live := np.arange(PICKS) < picks))
        self.write(name + "/scale", pieces(live * scale))
        self.repeats(name + "/", "latent/latent gathered/gathered", len(w["rest/latent_in"]), latent)
        self.repeats(name + "/", "shared/shared", len(w["mlp/shared_up"]), shared)
        if not source:
            self.repeats(name + "/", "shares/share", 0, 128)
            self.repeats(name + "/", "sigmoids/sigmoid ranks/rank", frame["pool"] % 128 and 2**10, frame["pool"])
            return self.repeats(name + "/", "picked/picked", 0, frame["chosen"] * picked)
        blocks = [
            (
                i
                if i // (picked // 128) < picks + PICKS * (seats[-1] >= 0)
                and i % (picked // 128) * 128 < experts.shape[1]
                else -1
            )
            for i in range(frame["chosen"] * picked // 128)
        ]
        self.alike += [
            {
                "buffers": [name + "/picked", name + "/picked/picked"],
                "row": 128 * len(blocks),
                "labels": blocks,
                "live": 128 * (max(blocks) + 1),
            }
        ] * (-1 in blocks)
