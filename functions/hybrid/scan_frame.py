# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a state-space block into the frame. The model's groups come first, and in each its heads."""

import math

import numpy as np
from torch.nn.functional import pad

from functions.exact.frame import NOTHING, pieces
from functions.hybrid.scan_format import CHANNELS, LOG, RATE, STATES, TAPS, WINDOWS


def made_up_scan(width, scan_heads, groups):
    """The shapes of a block's tensors after "mixer.", and what config.json says of them."""
    inner, conv = scan_heads * CHANNELS, scan_heads * CHANNELS + 2 * groups * STATES
    shapes = {
        "in_proj.weight": (inner + conv + scan_heads, width),
        "conv1d.weight": (conv, 1, TAPS),
        "conv1d.bias": (conv,),
        "out_proj.weight": (width, inner),
        "norm.weight": (inner,),
        "dt_bias": (scan_heads,),
        "A_log": (scan_heads,),
        "D": (scan_heads,),
    }
    return shapes, {
        "mamba_num_heads": scan_heads,
        "mamba_head_dim": CHANNELS,
        "n_groups": groups,
        "ssm_state_size": STATES,
        "conv_kernel": TAPS,
    }


def rates(logs):
    """The logarithms of exp(log) / ln 2, each in four bf16 numbers."""
    x = np.rint((logs / math.log(2) - math.log2(math.log(2))).clip(-RATE, RATE) * 2**LOG).astype(np.int64)
    return pieces(np.stack([np.sign(x) * (abs(x) & 255 << 8 * i) for i in range(4)], -1) / 2**LOG)


class ScanFiller:
    def scan(self, name, source):
        """name is layerN. source is the prefix of the block's tensors, or False for an idle block. Idle heads forget at once."""

        def grouped(key, w, room, length, sides=1):
            blocks = [side * own + g if g < own else -1 for side in range(sides) for g in range(groups)]
            self.put(
                f"{name}/{key}",
                w.reshape(sides * own, -1, w.shape[-1]) if source else NOTHING[..., :1],
                room,
                length,
                blocks,
            )

        frame, c = self.frame, self.model.config
        epsilon = max(c.get("layer_norm_epsilon", c["rms_norm_eps"]), 0 if source else 2**-19)
        assert epsilon >= 2**-20
        groups, members, width = frame["groups"], frame["scan_heads"] // frame["groups"], frame["width"]
        own, heads, w, logs = (
            0,
            members,
            dict.fromkeys("z x bc step x_taps bc_taps x_bias bc_bias gain bias skip".split()),
            np.full((groups, members), 2.0 * RATE),
        )
        if source:
            assert (c["mamba_head_dim"], c["ssm_state_size"], c["conv_kernel"]) == (
                CHANNELS,
                STATES,
                TAPS,
            ) and not c.get("mamba_proj_bias")
            own, sizes = c["n_groups"], [c["mamba_num_heads"] * CHANNELS, 2 * c["n_groups"] * STATES]
            heads = c["mamba_num_heads"] // own
            w = dict(
                zip(
                    w,
                    [
                        *self.read(source + "in_proj.weight").split([sizes[0], *sizes, own * heads]),
                        *self.read(source + "conv1d.weight")[:, 0].split(sizes),
                        *self.read(source + "conv1d.bias")[:, None].split(sizes),
                        *(self.read(source + key)[:, None] for key in ("norm.weight", "dt_bias", "D")),
                    ],
                )
            )
            logs[:own, :heads] = self.read(source + "A_log").double().view(own, heads)
        for key, x in w.items():
            sides, room = (
                (2, STATES)
                if "bc" in key
                else (1, members) if key in ("step", "bias", "skip") else (1, members * CHANNELS)
            )
            grouped(
                "rest/" * (key not in ("bias", "skip")) + "scan_" + key,
                x,
                room,
                TAPS if "taps" in key else width if key in ("z", "x", "bc", "step") else 1,
                sides,
            )
        out = self.read(source + "out_proj.weight") if source else NOTHING
        if heads < members:
            out = pad(out.unflatten(1, (own, -1)), (0, (members - heads) * CHANNELS)).flatten(1)
        self.put(name + "/rest/scan_out", out, width, groups * members * CHANNELS)
        self.write(name + "/scan_rate", rates(logs))
        self.write(name + "/scan_numbers", pieces([heads * CHANNELS, epsilon * heads * CHANNELS], 4))
        self.repeats(
            name + "/",
            "scan_z/gate scan_x/scan_gate scan_x/scan_x scan_g/scan_gated scan_x_sums scan_y",
            own * members * CHANNELS,
            groups * members * CHANNELS,
        )
        self.repeats(
            name + "/",
            "scan_steps scan_curves scan_state norm_scan" + " scan_floors scan_counts" * (not own),
            128 * own,
            128 * groups,
        )
        self.repeats(name + "/", "scan_marks", 128 * own, 128 * groups, items=WINDOWS * groups * members)
        if not own:
            self.repeats(name + "/", "scan_bc/scan_gate scan_bc/scan_whole scan_bc_sums", 0, 2 * groups * STATES)
