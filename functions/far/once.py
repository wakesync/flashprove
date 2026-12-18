# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's one-time program: that of ../exact, with the words that tokens.py adds.

python3 -m functions.far.once PROGRAM [setting=value ...] [a size]
"""

import sys

import plan.once
from functions.exact import once as exact
from functions.exact.format import GRID, TURN_TOP
from functions.exact.rules import SIZES, settings
from functions.far.tokens import HEAT_GRID, HEATS, WIDE, Tokens, planner, public_words
from plan.program import PRIME
from statement import turns
from statement.choices import fixes
from functions.far.record import sees_far


class Once(exact.Once, Tokens):
    menu = {"most": 2, "still": False}

    def free_turns(self):
        return [i for i in super().free_turns() if not sees_far(i, self.config)]

    def heard(self, layer, words, due):
        return words[f"layer{layer}/heard"]

    def state(self, weights):
        """q's turn and its heat each have two pieces of at most 2. So their product keeps to exact's range and grid.
        The words far and heat, and the turns of layers that see far, have public values.
        A head that hears no source has zeros in o's matrix, so it adds nothing in the exact function either."""
        F, once, others, (trig, half), (heat, piece) = self.F, self.once, {}, self.trig, self.heats
        assert 2**TURN_TOP >= 4 * 4 and F.engine.settings.fixes.keys() <= {"rotary", "strict", "pins"}
        for key, w in weights.items():
            layer, _, name = key.removeprefix("layer").rpartition("/")
            public = public_words(int(layer), self.config).get(name) if layer.isdigit() else None
            match name:
                case "turn_q" if public:
                    total = once.bf16(w, -2, 2, HEAT_GRID - GRID).sum(half)
                    F.rule(total - F.public(trig, [public << 2 * HEAT_GRID - GRID, 0]))
                case "turn_q" if fixes(F, "rotary"):
                    once.bf16(w, -2, 2, turns.UNIT)
                case "turn_q":
                    once.member(w, plan.once.bf16_words(-2, 2, HEAT_GRID - GRID), "bf16")
                case "turn_k" if public:  # Among the bf16 numbers only 1 and 0 have these residues.
                    once.bf16(w, 1 - 2 ** (TURN_TOP - 1), 2 ** (TURN_TOP - 1) - 1, -GRID)
                    F.rule(rule := w - F.public((trig, half), [(public << HEAT_GRID - GRID) % PRIME, 0, 0, 0]))
                    F.in_field.add(rule)
                case "heat" if unread := [0] * (HEATS - len(public)):
                    total = once.bf16(w, -2, 2, -HEAT_GRID).sum(piece)
                    F.rule(F.public(heat, [1] * len(public) + unread) * total - F.public(heat, public + unread))
                case "heat":
                    F.rule(once.bf16(w, -2, 2, -HEAT_GRID).sum(piece) - public[0])
                case "heard":  # A head's source, or none.
                    F.rule(once.bf16(w, 0, 1, 0) * (1 - weights[f"layer{layer}/sources"]))
                    self.zero((1 - w.sum(self.source)) * self.weights(int(layer))[0]["o"])
                case "o":
                    once.bf16(w, unit=133)
                case "far":
                    F.rule(once.bf16(w, 0, 1, 0) - public)
                case _:
                    others[key] = w
        super().state(others)


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[2:]), *SIZES.keys() & sys.argv, kind=Once).run()
    F.finish(sys.argv[1])
    print(F.report())
