# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Committed words that their bits spell (spec/PROTOCOL.md, section 6)."""

from plan.moves import rules
from plan.moves.syntax import ONE, constants, define, equal, variables


class Wholes:
    def has_width(self, words, width, stated, d, groups=None):
        """Once the words' bits are committed. The leaf 'stated' has the words on these groups, by default (k, card and left)."""
        card, left, b = variables(card=self.cards, left=words.axes["left"], b=width)
        word, array = self.array(words, card=card, left=left, k=d), (yield "bits", words)["bits"]
        coins = yield "numbers", array
        vs, entry = [card, left, d, b], self.array(array, card=card, left=left, k=d, bit=b)
        bits, half, powers = (
            define("bits of sums", vs, entry),
            2 ** (width - 1),
            constants(*(2**n for n in range(width))),
        )
        weights = self.array(coins["g"], left=(card, left)), self.array(coins["g2"], k=d)
        self.join(spelled := equal(word, (powers(b) * entry).sum(b), -half * ONE), *weights)
        self.join(squares := rules.is_bit(entry), self.array(coins["coin"], bit=b), *weights)
        bounds = self.infer(rules.bitWithin(bits, vs), by=[bits, squares])
        terms = [-half * ONE, *(2**n * bits(card, left, d, n) for n in range(width))]
        self.infer(
            rules.withinFlat(stated, groups or [[d], [card, left]], terms, bounds, -half, half),
            by=[stated, bits, powers],
            adding=[(spelled, -ONE)],
        )
        return array, powers, spelled, squares
