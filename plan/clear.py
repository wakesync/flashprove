# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Coins that are bytes, and weights that only the prover lays out (spec/MACHINE.md, section 12)."""

from types import SimpleNamespace

from plan.equation import Summand


class Clear:
    # Coins that all branches share

    def common_toss(self, bits=None):
        self.largest(0)
        self.work(bits)
        self.largest(0)

    def common_coins(self, **axes):
        first = self.p.first(self.largest(self.p.label()))
        coins = self.coins(apart=True, **axes)
        self.p.lines[-1].fields["first"] = first
        return coins

    def toss_bytes(self, n, packed=False):
        """From the latest toss. All branches get the same, and as many as the one that needs most."""
        with self.p.clear_lines():
            return self.p.bytes(self.largest(n), self.largest(self.p.label()), packed)

    # Hidden weights

    def hide(self, array):
        """Call this before any term reaches the array's buffer. Its weights then become a masked operand."""
        self.hiding[array.buffer] = SimpleNamespace(then=[], squares=False)

    def hidden(self, array, step=None):
        """The prover's weights, which get all that the verifier's get. What is added here is the hidden part."""
        if step:
            self.when_reduced(array, step)
        return array.but(buffer=self.p.twins[self.weight(array).buffer])

    def when_reduced(self, array, step):
        """step(s) must take the term s.coefs[1] x (its share of the hidden part, at the point of the summand s)."""
        self.hiding[array.buffer].then.append(step)

    def linear(self, weights, array):
        if array.buffer not in self.hiding:
            return Summand([weights], [array])
        s = Summand([], [array, weights.but(buffer=self.p.twins[weights.buffer])])
        s.known = weights
        return s

    def squared(self, weights, array):
        if weights.buffer not in self.p.twins:
            return Summand([weights], [array, array])
        s = Summand([], [array, array, weights.but(buffer=self.p.twins[weights.buffer])])
        s.known = weights
        return s

    def reduced(self, s, squares=None):
        """After the sum-check on a summand from linear(), and perhaps one from squared()."""
        if hiding := self.hiding.pop(s.secret[0].buffer, None):
            if hiding.squares:
                self.constant(squares.coefs[1], self.p.value_at(squares.known, squares.at, squares.r))
                s.squares = squares
            self.constant(s.coefs[1], self.p.value_at(s.known, s.at, s.r))
            for step in hiding.then:
                step(s)
