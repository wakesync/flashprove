# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The program that proves, once, that the committed weights are finite bf16 numbers, and that the small words fit the frame. See FUNCTION.md.

    python3 -m functions.exact.once PROGRAM [setting=value ...] [a size]

Every norm then has a factor, and every sum keeps to its site's range, whatever the text.
"""

import sys

import numpy as np

import plan.once
from functions.exact.format import SCORE_UNIT, TURN_TOP
from functions.exact.rules import SIZES, WIDE, Exact, planner, settings
from plan.tensors import Axis, size
from statement import turns
from statement.choices import bits, fixes, signs
from statement.fixed import has_menu, pinned, strict

UNIT = 64  # A norm's width and epsilon are multiples of 2^-UNIT.


class Once(Exact):
    menu = {}  # what turns.of_floats is told besides
    adders = "o", "down", "routed_down"  # the matrices that add to the stream

    def __init__(self, config, **options):
        super().__init__(config, **options | {"once": True})
        self.once, self.totals, self.rows = plan.once.Once(self.F), {}, {}

    def state(self, weights):
        F, once, (number, piece), widest = self.F, self.once, self.numbers, self.config["width"]
        for key, w in weights.items():
            match key.split("/")[-1]:
                case "numbers" | "numbers1" | "numbers2":
                    totals = self.totals[key] = once.bf16(w, 0, widest, UNIT).sum(piece)
                    once.apart = widest > 2**13  # as with fewer limbs
                    once.within(totals - F.public(number, [1 << UNIT, 1]), 0, widest - 1 << UNIT)
                    once.apart = False
                case "turn_q" | "turn_k" if has_menu(F):
                    once.bf16(w, -4, 4, turns.UNIT)
                case "turn_q" | "turn_k":
                    once.bf16(w, 1 - 2 ** (TURN_TOP - 1), 2 ** (TURN_TOP - 1) - 1)
                case "sources":
                    F.rule(once.bf16(w, 0, 1, 0).sum(self.source) - 1)
                case "dense" | "unused" | "awake" | "tenants":
                    once.bf16(w, 0, 1, 0)
                case "lines" if "unused" in weights:
                    once.bf16(w, unit=133)
                case "router" if strict(F, "routers"):
                    once.bf16(w, unit=133)
                case "o" if strict(F, "groups") or strict(F, "width"):
                    once.bf16(w, unit=133)
                case name if name in ("lines", *self.adders) and strict(F, "width"):
                    once.bf16(w, unit=133)
                case _:
                    once.bf16(w)

    def state_turns(self, words):
        on = words[f"layer{self.with_kind('*')[0]}/turn_k"].axes[:-1]
        given = self.F.engine.settings.fixes
        on_menu = turns.of_floats(self.F, given, on, 2**-SCORE_UNIT, **self.menu)
        for layer in self.free_turns():
            self.rows[layer] = on_menu(self.once, *(words[f"layer{layer}/turn_{side}"].sum(self.trig[1]) for side in "kq"))

    def state_pins(self, pins, words, V, unused):
        """The public values of the text (statement/FIXES.md, section 3)."""
        F, (number, _) = self.F, self.numbers
        among = lambda hot, rows: F.rule((F.public(hot.axes, np.isin(range(size(hot.axes)), rows)) * hot).sum(hot.axes) - 1)
        if least := pins["width"]:
            F.rule(self.live.at({self.D: least - 1}) - 1)
        if epsilon := pins["epsilon"]:
            F.rule(next(iter(self.totals.values())).at({number: 1}) - epsilon)
        if used := pins["used"]:
            F.rule(unused - F.public(V, 1 * (np.arange(size(V)) >= used)) if used < size(V) else 1 * unused)
        if groups := pins["groups"]:
            among(self.group, np.array(groups) - 1)
        for i, own in enumerate(pins["layers"]):
            if "dense" in own:
                F.rule(words[f"layer{i}/dense"].at({self.numbers: 0}) - own["dense"])
            if "rows" in own:
                among(self.rows[i], own["rows"])
            self.state_kinds(i, own, words)

    def state_kinds(self, i, own, words):
        assert own.keys() <= {"dense", "rows"}

    def zero(self, rule):
        """Of the bf16 numbers only 0 is a multiple of the prime."""
        self.F.rule(rule)
        self.F.in_field.add(rule)

    def state_routers(self, words):
        for i in self.with_kind("G"):
            self.zero(words[f"layer{i}/dense"].at({self.numbers: 0}) * self.weights(i)[0]["router"])

    def state_groups(self, words):
        """Head i reads source i mod K, or adds nothing. K is secret, and the same in all layers."""
        F, once, heads, sources = self.F, self.once, self.config["heads"], self.config["sources"]
        K, other, later = Axis("group", n := -(-sources // 8) * 8), Axis("other_group", n), Axis("later_head", heads)
        k, i = np.c_[1 : n + 1], np.arange(heads)
        reads = ((i % k)[..., None] == np.arange(sources)) & (i < heads // k * k)[..., None]
        reads, live = F.public((K, self.H, self.source), 1 * reads), F.public(K, 1 * (k.ravel() <= min(heads, sources)))

        # The prover takes the K under which the most heads, from the first on, have their source in the first layer with heads.
        missed = 1 - (reads * words[f"layer{self.with_kind('*')[0]}/sources"]).sum(self.source)
        kept = signs(once, -(F.public((later, self.H), np.tri(heads, dtype=int)) * missed).sum(self.H), 14).sum(later)
        offered = F.public(K, np.isin(k.ravel(), own)) if (own := (fixes(F, "pins") or {}).get("groups")) else live
        rank = offered * (n * kept + F.public(K, n + 1 - k.ravel()))
        hot = self.group = bits(once, signs(once, -signs(once, rank.at({K: other}) - rank - 1, 28).sum(other), 14))
        F.rule((live * hot).sum(K) - 1)
        due = (live * hot * reads).sum(K)
        for layer in self.with_kind("*"):
            F.rule(self.heard(layer, words, due) * (1 - due))

    def heard(self, layer, words, due):
        """A head's source, or none."""
        heard = bits(self.once, (sources := words[f"layer{layer}/sources"]) * due)
        self.F.rule(heard * (1 - sources))
        self.zero((1 - heard.sum(self.source)) * self.weights(layer)[0]["o"])
        return heard

    def state_width(self, embedding):
        """All norms have one epsilon, and one width n. The stream is 0 from channel n on, since all that adds to it is."""
        F, (number, _), D = self.F, self.numbers, self.D
        first, *others = self.totals.values()
        width = first.at({number: 0})
        live = self.live = bits(self.once, signs(self.once, width - F.public(D, [j + 1 << UNIT for j in range(size(D))]), UNIT + 20))
        F.rule((F.public(D, [*range(1, 2 * size(D), 2)]) * live).sum(D) - live.sum(D) * live.sum(D))  # as in vocabulary
        F.rule(width - 2**UNIT * live.sum(D))
        for totals in others:
            F.rule(totals - first)
        for rest, mlp in map(self.weights, range(self.config["layers"])):
            for key in (key for key in self.adders if key in rest | mlp):
                self.zero((1 - live) * (rest | mlp)[key])
        self.zero((1 - live) * embedding)

    def with_kind(self, kind):
        """The layers with attention (*), or with experts."""
        return range(self.config["layers"]) if kind == "*" else self.routed

    def free_turns(self):
        return self.with_kind("*")

    def vocabulary(self, V, lines, unused):
        """The unused tokens are the last ones, since no other n odd numbers add up to only n^2. They aren't all, and their lines are 0."""
        F = self.F
        F.rule((F.public(V, [*range(2 * size(V) - 1, 0, -2)]) * unused).sum(V) - unused.sum(V) * unused.sum(V))
        F.rule(unused.at({V: 0}))
        self.zero(unused * lines)

    def run(self):
        F, ends = self.F, self.ends()
        for layer in range(self.config["layers"]):
            with F.tag(f"layer{layer}"):
                for weights in self.weights(layer):
                    F.wait(weights)
                    self.state(weights)
        for weights in ends.embedding, ends.head:
            F.fetch(weights)
            F.wait(weights)
            self.state(weights)
        self.vocabulary(ends.V, **ends.head)
        self.state(self.all_words())
        if has_menu(F):
            self.state_turns(self.all_words())
        strict(F, "routers") and self.state_routers(self.all_words())
        strict(F, "groups") and self.state_groups(self.all_words())
        strict(F, "width") and self.state_width(ends.embedding["lines"])
        if pins := pinned(F, self.config):
            self.state_pins(pins, self.all_words(), ends.V, ends.head["unused"])
        self.once.prove()
        return F


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[2:]), *SIZES.keys() & sys.argv, kind=Once).run()
    F.finish(sys.argv[1])
    print(F.report())
