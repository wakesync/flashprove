# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The ends that all models share: 2^18 tokens, a gain on the logits, and a safeguard as wide as the class. See FUNCTION.md."""

from functions.ends.rules import Ends
from functions.ends.safeguard import Safeguard


class Wide(Safeguard):
    def probe(self, x, capped=0):
        self.weights.padded = True
        line = self.ends.narrowed(self.words.at({self.line: self.probed}))
        return self.add((x * line).sum(self.ends.D), self.level_bits(x.array.buffer.digits), capped)


class Shared(Ends):
    safeguard_kind = Wide

    def __init__(self, *args, channels, narrowed, gain, own, **settings):
        """'narrowed' takes a tensor from all the class's channels to the model's. 'own' is for the calls: gain, used and stops."""
        super().__init__(*args, framed=True, **settings)
        self.channels, self.narrowed, self.gain, self.own = channels, narrowed, gain, own

    def logits(self, X, lines):
        return self.gain * super().logits(X, lines)

    def head_args(self, first, slots):
        args = super().head_args(first, slots)
        del args["private"]
        return args | self.own
