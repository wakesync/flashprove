# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's sums under short coins. See spec/PROTOCOL.md, section 6."""

from types import SimpleNamespace

from plan.moves import rules
from plan.moves.syntax import ONE, Claim, define


class HonestSieves:
    def sieved(self, words, index, Z, digits, claim, width):
        zs, half = Z.claim.free, 2 ** (width - 1)
        sums = claim.sums = define("true sums", zs, 0 * ONE, *(-t for t in claim.terms[1:]))
        sums.small, raised = rules.within(sums, -half, half - 1), define(
            "raised sums", zs, *(terms := [sums(*zs), half * ONE])
        )
        self.by_rule(rules.withinBy(raised, zs, terms, [sums.small], 0, 2 * half - 1))
        word = self.fills(words, index, sums(*digits))
        self.holds(claim, [Z, sums], [(*word, -Z.around)])
        return SimpleNamespace(index=index, digits=digits, by=[*word, raised], bits=self.binary(raised, width))

    def sieved_bits(self, fill, array, powers, spelled, squares):
        (bits, are_bits, spells), b = fill.bits, squares.free[-1]
        entry = self.fills(array, fill.index | {"bit": b}, bits(b, *fill.digits))
        self.holds(spelled, [*entry, spells, *fill.by])
        self.holds(squares, [*entry, are_bits])

    def sieve_fits(self, claim, groups, terms, bounds, by=()):
        bounds += (rules.within(x, 0, 1) for x in Claim(terms).leaves if x.name == "pool")
        self.by_rule(rules.withinFlat(claim.sums, groups, terms, bounds, *claim.sums.small[-2:]), by=[claim.sums, *by])

    def chain_fits(self, claim, groups, terms, levels, by):
        bounds = [self.by_rule(x.small, by=[x])[0] for x in levels]
        own = [
            self.by_rule(rules.withinBy(x, x.claim.free, [-x.claim.terms[1]], [self.sizes[x.reads[0]]], 0, 1))[0]
            for x in (t.leaves[-1] for t in terms)
        ]
        self.sieve_fits(claim, groups, terms, bounds + own, by)

    def ring_fits(self, claim, groups, terms, tensors, longest):
        """A tie in front fixes the last variable."""
        bounds = []
        for a, (tested, *more) in ((y.a, y.layers) for y in tensors):
            small = self.sizes[self.leaf(a)] if a.name.endswith("/copy") else self.honest_size(a)
            [small] = self.by_rule(
                rules.withinBy(tested, tested.claim.free, [self.bare(a)], [small], *small[-2:]),
                **{"by": [tested, *x] for x in [self.absorbs(a)] if x},
            )
            for flat, wide in [more] * bool(more):
                entry, rows = tested.claim.terms[0], flat.claim.terms[1].bound
                digits = [[v] if v in entry.free else list(rows) for v in flat.claim.free]
                [small] = self.by_rule(rules.withinFlat(flat, digits, [entry], [small], *small[-2:]), by=[flat])
                [small] = self.by_rule(
                    rules.withinBy(wide, wide.claim.free, [-wide.claim.terms[1]], [small], *small[-2:])
                )
            bounds.append(small)
        self.sieve_fits(
            claim,
            groups,
            [t._replace(bound=(*(v for v in t.bound if v is not longest), longest)) for t in terms],
            bounds,
        )
