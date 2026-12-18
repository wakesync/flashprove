# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The menu's calls in Python (cpu/TRACE.md): those of its families, but for what the menu lays out otherwise."""

import numpy as np

from functions.gained import model as gained
from functions.ints import model as ints
from functions.ints.settings import GROUP, HEAD, curve_planes, curve_value
from functions.menu import far_model
from functions.menu.broad import ANGLES
from functions.menu.folded import tiles
from functions.menu.long_ends import move
from functions.menu.rules import Menu
from functions.super import model as hybrid


class Call(ints.Call):
    def route(self, x):
        super().route(x)
        logits, cards, room = self.sums(x, "router"), self.config["cards"], self.args["room"]
        e = np.arange(logits.shape[1])
        number, chosen = e + e // (len(e) // cards) * ((room - len(e)) // cards), logits.argmax(1)[:, None]
        self.lay_words(
            "choice",
            gap=room * (logits.max(1, keepdims=True) - logits) + number - number[chosen],
            hot=1 * (e == chosen),
        )

    def attend(self):
        a, n, heads = self.args, self.config["positions"], self.config["key_heads"]
        q, k, v = (
            self.bufs.get(role, self.bufs["k"]).reshape(self.tokens // n, n, -1, heads, HEAD).transpose(0, 2, 3, 1, 4)
            for role in "qkv"
        )
        scores = self.scores(ints.times(q, k))
        hidden = np.triu(np.ones((n, n), np.int64), 1) + ints.ends.unseen(self.starts(), None)[:, None, None]
        top, (rows, columns, _) = np.where(hidden, -a["bound"], scores).max(-1, keepdims=True), tiles(n // 32)

        def folded(x):
            """To (slot, row, position, fold, head, key)."""
            x = np.broadcast_to(x, scores.shape).reshape(len(q), -1, n // 32, 32, n // 32, 32)
            return x.transpose(0, 2, 4, 3, 1, 5)[:, rows, columns].swapaxes(2, 3)

        gap = np.where(folded(hidden), a["ceiling"], folded(top)) - folded(scores)
        planes = curve_planes(a["exp"], gap)
        coarse, fine = (curve_value(form, planes) for form in a["exp"]["forms"])
        self.put(coarse=coarse, fine=fine, P=coarse * fine, at_top=1 * (gap == 0))
        self.lay("scores", planes)

        gap = np.where(hidden, a["ceiling"], top) - scores
        P = np.prod([curve_value(form, curve_planes(a["exp"], gap)) for form in a["exp"]["forms"]], 0)
        self.average(
            top, (gap == 0).sum(-1, keepdims=True), P.sum(-1, keepdims=True), ints.times(P, v.swapaxes(-1, -2))
        )


class Reaching(far_model.Reaching, Call):
    pass


class Broad(ints.WideCall, Call):
    def number(self, e):
        """An expert's number in the room."""
        experts, cards = self.config["experts"], self.config["cards"]
        return e + e // (experts // cards) * ((self.args["room"] - experts) // cards)

    def route(self, x):
        ints.Call.route(self, x)
        self.lay_words("choice", expert=self.number((self.sums(x, "router") + self.args["bias"]).argmax(1)[:, None]))

    def project(self):
        n = self.args["angles"]
        self.args = self.args | {"rotary": n >= 0}
        self.bufs = self.bufs | {f: np.reshape(self.config[f], (ANGLES, -1))[n] for f in ("cos", "sin")}
        super().project()

    def output_factor(self, name, y):
        return (
            super().output_factor(name, y) if "second_sums" in self.bufs else int(self.args[f"{name}_norm"]["target"])
        )

    def sums(self, x, role):
        return super().sums(x, role) if role in self.bufs else None

    def norm_words(self):
        root, left = self.rows("found").reshape(self.tokens, -1, 2).transpose(2, 0, 1)
        self.lay_words("roots", root=root, left=left, spare=2 * root - left)
        self.lay_words("factors", **ints.floor_words(int(self.args["target"]), root + 1))

    def lay_blocks(self, picks, shares):
        self.put(addresses=picks[:, : self.args["chosen"]], shares=shares[:, : self.args["chosen"]])

    def neurons(self):
        a, x = self.args, self.rows("features")
        self.put(gate_sums=(g := self.sums(x, "gate")), u=(u := self.sums(x, "up")))
        h = self.half(half := a["halves"][0], "", g, u)
        out = a["keep"] * self.rows("before") + self.output_factor("down", self.sums(h, "second_down")) * self.sums(
            h * np.repeat(half["counts"], GROUP), "down"
        )
        if "aside" in self.bufs:
            out += a["aside"] * self.rows("aside")
        for half in a["halves"][1:]:
            picks, x, experts = self.rows("addresses"), self.rows("routed_features"), self.config["experts"]

            def sums(x, role):
                w = self.bufs["routed_" + role].reshape(experts, -1, x.shape[-1])
                y = np.empty((*picks.shape, w.shape[1]), np.int64)
                for e in np.unique(picks):
                    y[picks == e] = ints.times(np.broadcast_to(x, (*picks.shape, x.shape[-1]))[picks == e], w[e])
                return y

            g, u = (sums(x[:, None], role).reshape(self.tokens, -1) for role in ("gate", "up"))
            self.put(routed_gate_sums=g, routed_u=u)
            h = self.half(half, "routed_", g, u) * np.repeat(half["counts"], GROUP)
            out += (self.rows("shares")[..., None] * sums(h.reshape(*picks.shape, -1), "down")).sum(1)
        self.put(out=out)


class Turning(far_model.Turning, Broad):
    pass


def call(name, args, bufs, config):
    if name == "menu_same":
        for role in (role for role in bufs if "in_" + role in bufs):
            bufs[role][:] = bufs["in_" + role]
    elif name == "menu_gather":
        far_model.gather(args, bufs, config)
    elif name == "menu_move":
        move(args, **bufs)
    elif name in ("gained_logits", "gained_cap_row", "gained_features"):
        getattr(gained, name[7:])(args, **bufs)
    elif name.startswith("ints_"):
        kinds = (Reaching, Turning) if "dealt" in config else (Call, Broad)
        getattr(kinds["shelf" in config](args, bufs, config), name[5:])()
    elif "scope" in args:
        hybrid.function = hybrid.function or Menu(*config["menu"], is_open=True, trial=True, plan=False).F
        hybrid.call(name, args | {"recipe": hybrid.function.named[args["scope"]]}, bufs, config)
    else:
        hybrid.call(
            name, {key: x for key, x in args.items() if key != "slots" or name.startswith("ends_")}, bufs, config
        )
